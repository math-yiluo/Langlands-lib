import Langlands.MathlibBase
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.StalkTransport
import WeilConjectures.SixFunctors.ProEtale.ScalarExtensionConstructible
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Scalar extension of monodromy matrices of finite locally constant sheaves

Every stalk element has a representative in the fibre of a finite étale scheme.
This describes how the Galois action commutes with sending a germ to its tensor
with one. Consequently extending a stalk basis extends its monodromy matrices.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.FiniteEtale AlgebraicGeometry.ProEtale
open scoped TensorProduct

namespace Langlands.AlgebraicGeometry

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (t : Spec (.of Ω) ⟶ X)

section Germs

variable {K : Type (u + 1)} [CommRing K] [Finite K]
  {F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} K)} (hF : Scheme.IsFiniteLocallyConstantSheaf F)

include hF in
set_option maxHeartbeats 1300000 in
/-- A stalk element of a finite locally constant module sheaf is the germ of
one of its sections on a finite étale scheme. -/
theorem exists_germ_finiteEtale
    (v : ((Scheme.pointSmallEtale t).sheafFiber (A := ModuleCat.{u + 1} K)).obj F) :
    ∃ (P : X.FiniteEtale) (w : (fiber t).obj P) (s : F.obj.obj (op P.obj)),
      (Scheme.pointSmallEtale t).toPresheafFiber P.obj w F.obj s = v := by
  let C := equivalenceFiniteLocallyConstant X
  let P := C.inverse.obj hF.toFLC
  let z := Scheme.FiniteLocallyConstant.stalkEquiv t hF.toFLC (hF.stalkEquiv t v)
  refine ⟨P, z.down, (C.counitIso.app hF.toFLC).hom.hom.hom.app (op P.obj) (ULift.up (𝟙 P.obj)), ?_⟩
  apply (hF.stalkEquiv t).injective
  apply (Scheme.FiniteLocallyConstant.stalkEquiv t hF.toFLC).injective
  have hs : (C.counitIso.inv.app hF.toFLC).hom.hom.app (op P.obj)
      ((C.counitIso.app hF.toFLC).hom.hom.hom.app (op P.obj) (ULift.up (𝟙 P.obj))) =
        ULift.up (𝟙 P.obj) := by
    change (((C.counitIso.app hF.toFLC).hom ≫ (C.counitIso.app hF.toFLC).inv).hom.hom.app
      (op P.obj)) (ULift.up (𝟙 P.obj)) = _
    rw [Iso.hom_inv_id]
    rfl
  have key : ∀ f : P.obj ⟶ P.obj, f = 𝟙 P.obj →
      (ULift.up ((Scheme.pointSmallEtale t).fiber.map f z.down) :
        ULift.{u + 1} ((Scheme.pointSmallEtale t).fiber.obj P.obj)) = z := by
    rintro f rfl
    rw [CategoryTheory.Functor.map_id]
    rfl
  have e₁ := Scheme.IsFiniteLocallyConstantSheaf.stalkEquiv_toPresheafFiber t hF P.obj z.down
    ((C.counitIso.app hF.toFLC).hom.hom.hom.app (op P.obj) (ULift.up (𝟙 P.obj)))
  have e₂ := Scheme.FiniteLocallyConstant.stalkEquiv_toPresheafFiber t hF.toFLC P.obj z.down
    ((C.counitIso.app hF.toFLC).hom.hom.hom.app (op P.obj) (ULift.up (𝟙 P.obj)))
  exact (congrArg (Scheme.FiniteLocallyConstant.stalkEquiv t hF.toFLC) e₁).trans
    (e₂.trans (key _ (congrArg ULift.down hs)))

variable (π : Type u) [Group π] [∀ P, MulAction π ((fiber t).obj P)]
  [PreGaloisCategory.IsNaturalSMul (fiber t) π]

set_option maxHeartbeats 1300000 in
/-- On a germ from a finite étale scheme, the stalk action moves the point of
the fibre and keeps the section. -/
theorem galoisRep_germ_finiteEtale (g : π) (P : X.FiniteEtale) (w : (fiber t).obj P)
    (s : F.obj.obj (op P.obj)) :
    hF.galoisRep t π g ((Scheme.pointSmallEtale t).toPresheafFiber P.obj w F.obj s) =
      (Scheme.pointSmallEtale t).toPresheafFiber P.obj (g • w) F.obj s := by
  let C := equivalenceFiniteLocallyConstant X
  let Q := C.inverse.obj hF.toFLC
  let f : P ⟶ Q := ObjectProperty.homMk
    (((C.counitIso.inv.app hF.toFLC).hom.hom.app (op P.obj) s).down)
  have e₁ := Scheme.IsFiniteLocallyConstantSheaf.stalkEquiv_toPresheafFiber t hF P.obj w s
  have e₂ := Scheme.IsFiniteLocallyConstantSheaf.stalkEquiv_toPresheafFiber t hF P.obj (g • w) s
  have e₃ := Scheme.FiniteLocallyConstant.stalkEquiv_toPresheafFiber t hF.toFLC P.obj w s
  have e₄ := Scheme.FiniteLocallyConstant.stalkEquiv_toPresheafFiber t hF.toFLC P.obj (g • w) s
  have hrep : hF.galoisRep t π g ((Scheme.pointSmallEtale t).toPresheafFiber P.obj w F.obj s) =
      (hF.stalkEquiv t).symm (Scheme.FiniteLocallyConstant.galoisSMul t π g hF.toFLC
        (hF.stalkEquiv t ((Scheme.pointSmallEtale t).toPresheafFiber P.obj w F.obj s))) := rfl
  refine hrep.trans ((Equiv.symm_apply_eq _).2 ?_)
  refine (congrArg (Scheme.FiniteLocallyConstant.galoisSMul t π g hF.toFLC) e₁).trans
    (Eq.trans ?_ e₂.symm)
  refine (Equiv.symm_apply_eq (Scheme.FiniteLocallyConstant.stalkEquiv t hF.toFLC)).2 ?_
  refine Eq.trans ?_ e₄.symm
  refine ULift.ext ?_
  exact (congrArg (fun y : (fiber t).obj Q ↦ g • y) (congrArg ULift.down e₃)).trans
    (PreGaloisCategory.IsNaturalSMul.naturality g f w).symm

end Germs

section ScalarExtension

variable {K L : Type (u + 1)} [Field K] [Finite K] [Field L] [Finite L] (φ : K →+* L)
  (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} K))

/-- Stalks at the geometric point commute with extension of scalars. -/
private def smallEtaleStalkExtendScalarsIso :
    etaleSheafExtendScalars φ X ⋙ (Scheme.pointSmallEtale t).sheafFiber (A := ModuleCat.{u + 1} L) ≅
      (Scheme.pointSmallEtale t).sheafFiber (A := ModuleCat.{u + 1} K) ⋙
        ModuleCat.extendScalars.{u + 1, u + 1, u + 1} φ :=
  haveI := (ModuleCat.extendRestrictScalarsAdj.{u + 1, u + 1, u + 1} φ).isLeftAdjoint
  Functor.isoWhiskerLeft (sheafToPresheaf _ _ ⋙
      (Functor.whiskeringRight _ _ _).obj (ModuleCat.extendScalars.{u + 1, u + 1, u + 1} φ))
      ((Scheme.pointSmallEtale t).presheafToSheafCompSheafFiberIso (ModuleCat.{u + 1} L)) ≪≫
    Functor.isoWhiskerLeft (sheafToPresheaf _ _)
      ((Scheme.pointSmallEtale t).presheafFiberCompIso
        (ModuleCat.extendScalars.{u + 1, u + 1, u + 1} φ))

omit [Finite K] [Finite L] in
set_option maxHeartbeats 1500000 in
private lemma scalarExtension_germ (P : X.FiniteEtale) (w : (fiber t).obj P)
    (s : F.obj.obj (op P.obj)) :
    letI : Algebra K L := φ.toAlgebra
    ((smallEtaleStalkExtendScalarsIso t φ).app F).inv
        ((1 : L) ⊗ₜ[K] ((Scheme.pointSmallEtale t).toPresheafFiber P.obj w F.obj s)) =
      (Scheme.pointSmallEtale t).toPresheafFiber P.obj w ((etaleSheafExtendScalars φ X).obj F).obj
        ((toSheafify X.smallEtaleTopology
          (F.obj ⋙ ModuleCat.extendScalars.{u + 1, u + 1, u + 1} φ)).app (op P.obj)
          ((1 : L) ⊗ₜ[K] s)) := by
  let _ : Algebra K L := φ.toAlgebra
  let T := ModuleCat.extendScalars.{u + 1, u + 1, u + 1} φ
  let Φ := Scheme.pointSmallEtale t
  let unitT := toSheafify X.smallEtaleTopology (F.obj ⋙ T)
  have := (ModuleCat.extendRestrictScalarsAdj.{u + 1, u + 1, u + 1} φ).isLeftAdjoint
  have h : T.map (Φ.toPresheafFiber P.obj w F.obj) ≫ ((smallEtaleStalkExtendScalarsIso t φ).app F).inv =
      unitT.app (op P.obj) ≫ Φ.toPresheafFiber P.obj w ((etaleSheafExtendScalars φ X).obj F).obj := by
    change T.map (Φ.toPresheafFiber P.obj w F.obj) ≫
      ((Φ.presheafFiberCompIso T).inv.app F.obj ≫ Φ.presheafFiber.map unitT) = _
    rw [← Φ.toPresheafFiber_presheafFiberCompIso_hom_app T P.obj w F.obj]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
    exact Φ.toPresheafFiber_naturality unitT P.obj w
  exact ConcreteCategory.congr_hom h ((1 : L) ⊗ₜ[K] s)

variable (π : Type u) [Group π] [∀ P, MulAction π ((fiber t).obj P)]
  [PreGaloisCategory.IsNaturalSMul (fiber t) π]
  (hF : Scheme.IsFiniteLocallyConstantSheaf F)

set_option maxHeartbeats 1800000 in
/-- After scalar extension of a stalk basis, the finite monodromy matrices are
obtained by applying the coefficient map entrywise. -/
theorem exists_basis_galoisRep_scalarExtension {n : ℕ}
    (b : Module.Basis (Fin n) K
      (((Scheme.pointSmallEtale t).sheafFiber (A := ModuleCat.{u + 1} K)).obj F)) :
    ∃ (h₁ : Scheme.IsFiniteLocallyConstantSheaf ((etaleSheafExtendScalars φ X).obj F))
      (b₁ : Module.Basis (Fin n) L (((Scheme.pointSmallEtale t).sheafFiber
        (A := ModuleCat.{u + 1} L)).obj ((etaleSheafExtendScalars φ X).obj F))),
      ∀ g, LinearMap.toMatrix b₁ b₁ (h₁.galoisRep t π g) =
        (LinearMap.toMatrix b b (hF.galoisRep t π g)).map φ := by
  let _ : Algebra K L := φ.toAlgebra
  let _ : Scheme.IsFiniteLocallyConstantSheaf F := hF
  let h₁ : Scheme.IsFiniteLocallyConstantSheaf ((etaleSheafExtendScalars φ X).obj F) :=
    inferInstance
  let b₁ := (b.baseChange L).map ((smallEtaleStalkExtendScalarsIso t φ).app F).symm.toLinearEquiv
  have h (g : π) (v : ((Scheme.pointSmallEtale t).sheafFiber (A := ModuleCat.{u + 1} K)).obj F) :
      h₁.galoisRep t π g (((smallEtaleStalkExtendScalarsIso t φ).app F).inv ((1 : L) ⊗ₜ[K] v)) =
        ((smallEtaleStalkExtendScalarsIso t φ).app F).inv ((1 : L) ⊗ₜ[K] hF.galoisRep t π g v) := by
    obtain ⟨P, w, s, rfl⟩ := exists_germ_finiteEtale t hF v
    exact (congrArg (h₁.galoisRep t π g) (scalarExtension_germ t φ F P w s)).trans
      ((galoisRep_germ_finiteEtale t h₁ π g P w _).trans
        ((scalarExtension_germ t φ F P (g • w) s).symm.trans
          (congrArg (fun x ↦ ((smallEtaleStalkExtendScalarsIso t φ).app F).inv ((1 : L) ⊗ₜ[K] x))
            (galoisRep_germ_finiteEtale t hF π g P w s).symm)))
  have hb₁ (j : Fin n) :
      b₁ j = ((smallEtaleStalkExtendScalarsIso t φ).app F).inv ((1 : L) ⊗ₜ[K] b j) :=
    (Module.Basis.map_apply _ _ _).trans
      (congrArg ((smallEtaleStalkExtendScalarsIso t φ).app F).symm.toLinearEquiv
        (Module.Basis.baseChange_apply _ _ _))
  have hr (x : L ⊗[K] (((Scheme.pointSmallEtale t).sheafFiber (A := ModuleCat.{u + 1} K)).obj F))
      (i : Fin n) :
      b₁.repr (((smallEtaleStalkExtendScalarsIso t φ).app F).inv x) i = (b.baseChange L).repr x i :=
    congrArg (fun y ↦ (b.baseChange L).repr y i)
      (((smallEtaleStalkExtendScalarsIso t φ).app F).symm.toLinearEquiv.symm_apply_apply x)
  refine ⟨h₁, b₁, fun g ↦ Matrix.ext fun i j ↦ ?_⟩
  let y := hF.galoisRep t π g (b j)
  calc LinearMap.toMatrix b₁ b₁ (h₁.galoisRep t π g) i j
      = b₁.repr (h₁.galoisRep t π g (b₁ j)) i := LinearMap.toMatrix_apply _ _ _ _ _
    _ = b₁.repr (((smallEtaleStalkExtendScalarsIso t φ).app F).inv ((1 : L) ⊗ₜ[K] y)) i :=
        (congrArg (fun x ↦ b₁.repr (h₁.galoisRep t π g x) i) (hb₁ j)).trans
          (congrArg (fun x ↦ b₁.repr x i) (h g (b j)))
    _ = (b.baseChange L).repr ((1 : L) ⊗ₜ[K] y) i := hr _ i
    _ = b.repr y i • (1 : L) := Module.Basis.baseChange_repr_tmul _ _ _ _ _
    _ = φ (b.repr y i) := by rw [Algebra.smul_def, _root_.mul_one]; rfl
    _ = (LinearMap.toMatrix b b (hF.galoisRep t π g)).map φ i j :=
        congrArg φ (LinearMap.toMatrix_apply _ _ _ _ _).symm

end ScalarExtension

section Compare

variable [ConnectedSpace X] {K : Type (u + 1)} [Field K] [Finite K]
  (π : Type u) [Group π] [TopologicalSpace π] [IsTopologicalGroup π] [CompactSpace π]
  [∀ P, MulAction π ((fiber t).obj P)] [PreGaloisCategory.IsFundamentalGroup (fiber t) π]
  {F G : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} K)}
  (hF : Scheme.IsFiniteLocallyConstantSheaf F) (hG : Scheme.IsFiniteLocallyConstantSheaf G) {n : ℕ}
  (b : Module.Basis (Fin n) K
    (((Scheme.pointSmallEtale t).sheafFiber (A := ModuleCat.{u + 1} K)).obj F))
  (b' : Module.Basis (Fin n) K
    (((Scheme.pointSmallEtale t).sheafFiber (A := ModuleCat.{u + 1} K)).obj G))

set_option maxHeartbeats 1300000 in
/-- Matching monodromy matrices in two stalk bases identify the finite locally constant sheaves. -/
def iso_of_galoisRep_matrices_eq (h : ∀ g : π, LinearMap.toMatrix b b (hF.galoisRep t π g) =
    LinearMap.toMatrix b' b' (hG.galoisRep t π g)) : F ≅ G := by
  let f := b.equivFun.trans b'.equivFun.symm
  have hf (g : π) : f.toLinearMap ∘ₗ (hF.galoisRep t π g) =
      (hG.galoisRep t π g) ∘ₗ f.toLinearMap := by
    ext v
    apply b'.equivFun.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, f,
      LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    have e₁ := LinearMap.toMatrix_mulVec_repr b b (hF.galoisRep t π g) v
    have e₂ := LinearMap.toMatrix_mulVec_repr b' b' (hG.galoisRep t π g) (f v)
    have e₃ : ⇑(b'.repr (f v)) = ⇑(b.repr v) := b'.equivFun.apply_symm_apply (b.equivFun v)
    rw [h g, ← e₃] at e₁
    exact e₁.symm.trans e₂
  let D := Scheme.galoisRepFunctor (s := t) (G := π) (Λ := K)
  let e : D.obj ⟨F, hF⟩ ≅ D.obj ⟨G, hG⟩ := Rep.mkIso (Representation.Equiv.mk f hf)
  exact (ObjectProperty.ι _).mapIso (D.preimageIso e)

end Compare

end Langlands.AlgebraicGeometry
