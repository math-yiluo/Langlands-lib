import Langlands.Geometry.Perverse.WeilTensor
import WeilConjectures.WeilSheaf.Native.NativeHomSingle
import WeilConjectures.WeilSheaf.IhomLisse.CompWeil
import WeilConjectures.WeilSheaf.FourierTateTwist.ConstantTwist

/-! # The closed structure on constructible Weil complexes -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.Pretriangulated.Opposite

namespace Langlands.Geometry.Perverse

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]

open ProEtaleWeilSheaf

-- Use the small Hom universe of the derived category in the definition of Weil complexes.
local instance (priority := 20000) : HasDerivedCategory.{u + 1} (ProEtaleWeilSheaf k ℓ X) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _

lemma weilTensor_symmetry (K M : WeilComplex k ℓ X) :
    Nonempty (weilTensor K M ≅ weilTensor M K) := by
  let C := nativeDerivedClosedComparison k ℓ X
  let := C.weilClosed.monoidal
  let := C.weilSymmetry
  exact ⟨ObjectProperty.isoMk _ (β_ K.obj M.obj)⟩

/-- Two tensor–Hom adjunctions compute the internal Hom out of a tensor product. -/
lemma weilHom_tensor (K M N : WeilComplex k ℓ X) :
    Nonempty (weilHom (weilTensor K M) N ≅ weilHom K (weilHom M N)) := by
  let C := nativeDerivedClosedComparison k ℓ X
  let := C.weilClosed.monoidal
  let e := ((C.weilClosed.adjunction (K.obj ⊗ M.obj)).ofNatIsoLeft
    (tensorRightTensor K.obj M.obj)).rightAdjointUniq
      ((C.weilClosed.adjunction K.obj).comp (C.weilClosed.adjunction M.obj))
  let u := C.homModels.nativeModel N.obj
  exact ⟨ObjectProperty.isoMk _
    ((u.symm.app (op (K.obj ⊗ M.obj))) ≪≫ e.app N.obj ≪≫
      (Prod.sectR (op K.obj) _ ⋙ C.homModels.weilHom).mapIso (u.app (op M.obj)) ≪≫
      (C.homModels.nativeModel (weilHom M N).obj).app (op K.obj))⟩

lemma weilTensor_dual (K M : WeilComplex k ℓ X) :
    Nonempty (weilDual (weilTensor K M) ≅ weilHom K (weilDual M)) := by
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (X ↘ Spec (.of k))
  exact weilHom_tensor K M (WeilComplex.dualizingComplex k ℓ X)

/-- Contravariant internal Hom into a fixed Weil complex. -/
def weilHomInto (M : WeilComplex k ℓ X) :
    (WeilComplex k ℓ X)ᵒᵖ ⥤ WeilComplex k ℓ X :=
  (WeilComplex.objectProperty k ℓ X).lift
    ((WeilComplex.objectProperty k ℓ X).ι.op ⋙ derivedHom k ℓ X M.obj)
    (fun K ↦ WeilComplex.objectProperty_derivedHom K.unop M)

lemma weilHomInto_exact (M : WeilComplex k ℓ X) :
    ∃ _ : (weilHomInto M).CommShift ℤ, (weilHomInto M).IsTriangulated := by
  obtain ⟨c, hc⟩ := DerivedCategory.exists_commShift_isTriangulated_bifunctorRHom
    (ihomBifunctor k ℓ X) M.obj
  let _ : (derivedHom k ℓ X M.obj).CommShift ℤ := c
  have : (derivedHom k ℓ X M.obj).IsTriangulated := hc
  let C := (WeilComplex.objectProperty k ℓ X).ι.op ⋙ derivedHom k ℓ X M.obj
  let cC : C.CommShift ℤ := by unfold C; infer_instance
  have hC : C.IsTriangulated := by unfold C; infer_instance
  let h : ∀ K, (WeilComplex.objectProperty k ℓ X) (C.obj K) :=
    fun K ↦ WeilComplex.objectProperty_derivedHom K.unop M
  exact ⟨Functor.CommShift.ofComp ((WeilComplex.objectProperty k ℓ X).liftCompιIso C h) ℤ,
    ObjectProperty.isTriangulated_lift _ C h⟩

lemma weilTensor_exact (M : WeilComplex k ℓ X) :
    ∃ Φ : WeilComplex k ℓ X ⥤ WeilComplex k ℓ X,
      ∃ _ : Φ.CommShift ℤ, Φ.IsTriangulated ∧
        ∀ K, Nonempty (Φ.obj K ≅ weilTensor K M) := by
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (X ↘ Spec (.of k))
  obtain ⟨_, _⟩ := WeilComplex.exists_commShift_isTriangulated_verdierDual k ℓ X
  obtain ⟨_, _⟩ := weilHomInto_exact (weilDual M)
  obtain ⟨b⟩ := WeilComplex.nonempty_iso_verdierDual_rightOp_comp_verdierDual k ℓ X
  let D := WeilComplex.verdierDual k ℓ X
  refine ⟨opOp _ ⋙ (weilHomInto (weilDual M)).op ⋙ D, inferInstance, inferInstance, fun K ↦ ?_⟩
  obtain ⟨e⟩ := weilTensor_dual K M
  exact ⟨D.mapIso e.op ≪≫ b.symm.app (weilTensor K M)⟩

private def singleHomIso (G : WeilSheaf k ℓ X) :
    Prod.sectR (op (WeilSheaf.toComplex.obj G).obj) _ ⋙
        (nativeDerivedClosedComparison k ℓ X).homModels.weilHom ≅
      (ihomFunctor k ℓ X G.obj).rightDerivedFunctor :=
  nativeWeilHomSingleIso G.obj 0 ≪≫
    Functor.isoWhiskerLeft _ (shiftFunctorZero _ ℤ) ≪≫ Functor.rightUnitor _

private def sheafHomTensorIso (F G : WeilSheaf k ℓ X) (hF : F.IsLisse) :
    ihomFunctor k ℓ X (F.tensorObj G hF).obj ≅
      ihomFunctor k ℓ X G.obj ⋙ ihomFunctor k ℓ X F.obj :=
  ihomFunctorIsoIhomFunctorCompIhomFunctor F.obj (adicConstant k ℓ X) G.obj hF ≪≫
    Functor.isoWhiskerRight
      ((ihomBifunctor k ℓ X).mapIso ((ihomFunctorAdicConstantIso k ℓ X).app G.obj).symm.op) _

private def derivedSheafHomTensorIso (F G : WeilSheaf k ℓ X) (hF : F.IsLisse) :
    (ihomFunctor k ℓ X (F.tensorObj G hF).obj).rightDerivedFunctor ≅
      (ihomFunctor k ℓ X G.obj).rightDerivedFunctor ⋙
        (ihomFunctor k ℓ X F.obj).rightDerivedFunctor := by
  have := preservesFiniteColimits_ihomFunctor F.obj hF
  exact Functor.rightDerivedFunctorNatIso (sheafHomTensorIso F G hF) ≪≫
    Functor.rightDerivedFunctorCompMapDerivedCategoryIso _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.rightDerivedFunctorIsoMapDerivedCategory _).symm

lemma weilTensor_sheaves (F G : WeilSheaf k ℓ X) (hF : F.IsLisse) :
    Nonempty (weilTensor (WeilSheaf.toComplex.obj F) (WeilSheaf.toComplex.obj G) ≅
      WeilSheaf.toComplex.obj (F.tensorObj G hF)) := by
  let C := nativeDerivedClosedComparison k ℓ X
  let := C.weilClosed.monoidal
  let A := (WeilSheaf.toComplex.obj F).obj
  let B := (WeilSheaf.toComplex.obj G).obj
  let T := (WeilSheaf.toComplex.obj (F.tensorObj G hF)).obj
  let e := (((C.weilClosed.adjunction A).ofNatIsoRight (singleHomIso F)).comp
    ((C.weilClosed.adjunction B).ofNatIsoRight (singleHomIso G))).leftAdjointUniq
      ((C.weilClosed.adjunction T).ofNatIsoRight
        (singleHomIso _ ≪≫ derivedSheafHomTensorIso F G hF))
  exact ⟨ObjectProperty.isoMk _
    ((tensorRight B).mapIso (λ_ A).symm ≪≫ e.app (𝟙_ _) ≪≫ λ_ T)⟩

theorem weilTensorComparison : WeilTensorStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ _
  exact ⟨fun K M ↦ ⟨weilTensor_symmetry K M, weilTensor_dual K M⟩,
    weilTensor_exact, weilTensor_sheaves⟩

end Langlands.Geometry.Perverse
