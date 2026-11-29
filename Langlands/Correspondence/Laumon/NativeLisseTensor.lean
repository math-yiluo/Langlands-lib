import Langlands.MathlibBase
import WeilConjectures.WeilSheaf.TensorHomAdjunction
import WeilConjectures.WeilSheaf.Bidual
import WeilConjectures.WeilSheaf.FourierInversion.TensorLisse
import WeilConjectures.CategoryTheory.Monoidal.Mod.TensorDualToIhomMap
import WeilConjectures.WeilSheaf.SixFunctors.DerivedWeilTensorOperations

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal
open AlgebraicGeometry AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance] Sheaf.monoidalCategory Sheaf.braidedCategory Sheaf.symmetricCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.ProEtale

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}

private lemma isIso_upperStar_map_tensorDualToIhom {V : Scheme.{u}} (g : V ⟶ X)
    [WeaklyEtale g] (M N : AdicSheaf ℓ X) {n : ℕ}
    (e : (adicUpperStar ℓ g).obj M ≅ ⨁ fun _ : Fin n ↦ AdicSheaf.unit ℓ V) :
    IsIso ((adicUpperStar ℓ g).map (Mod.tensorDualToIhom M N)) := by
  let unit := AdicSheaf.unit ℓ X
  let φ := adicUpperStar ℓ g
  let F := ProEtale.upperStar (WeilCoefficients.{u} ℓ) g
  let r := adicUpperStarRingHom ℓ g
  have (P Q : Sheaf (Scheme.ProEt.topology X) (WeilCoefficients.{u} ℓ)) :
      IsIso (μ F P Q) :=
    inferInstanceAs (IsIso (μ (ProEtale.upperStar (WeilCoefficients.{u} ℓ) g) P Q))
  have : PreservesColimitsOfShape WalkingParallelPair (Mod.mapModComap (G := F) r) :=
    inferInstanceAs (PreservesColimitsOfShape WalkingParallelPair (adicUpperStar ℓ g))
  let b : (φ.obj ((AdicSheaf.ihom M).obj unit)) ⟶
      (AdicSheaf.ihom (φ.obj M)).obj (AdicSheaf.unit ℓ V) := adicUpperStarDualComparison ℓ g M
  have b_eq : b = (adicUpperStarIhomIso ℓ g M).hom.app unit ≫
      (AdicSheaf.ihom (φ.obj M)).map (adicUpperStarUnitIso ℓ g).hom := by
    apply Mod.uncurryHom_injective
    rw [Mod.uncurryHom_comp_ihom_map]
    exact (uncurryHom_adicUpperStarDualComparison (l := ℓ) g M).trans
      (congrArg (fun f ↦ f ≫ (adicUpperStarUnitIso ℓ g).hom.hom)
        (adicUpperStarIhomIso_evaluation g M unit)).symm
  have : IsIso b := by rw [b_eq]; infer_instance
  have hr : (adicUpperStarUnitIso ℓ g).hom.hom ≫ r = 𝟙 _ :=
    congrArg Mod.Hom.hom (adicUpperStarUnitIso ℓ g).hom_inv_id
  let c := adicUpperStarIhomIso ℓ g M
  let t := adicUpperStarTensorLeftIso ℓ g ((AdicSheaf.ihom M).obj unit)
  have h : t.inv.app N ≫ φ.map (Mod.tensorDualToIhom M N) ≫ c.hom.app N =
      (Mod.tensorLeftMap b).app _ ≫ Mod.tensorDualToIhom (φ.obj M) (φ.obj N) :=
    Mod.tensorLeftCompMapModComapIso_inv_app_map_tensorDualToIhom (G := F) r
      (fun _ _ ↦ Adjunction.μ_comp_map_braiding (upperStarLowerStarAdjunction _ g) _ _)
      M N (c.hom.app N) (adicUpperStarIhomIso_evaluation g M N) b
      (adicUpperStarUnitIso ℓ g).hom.hom hr (uncurryHom_adicUpperStarDualComparison g M)
  have : IsIso ((Mod.tensorLeftMap b).app (φ.obj N)) :=
    inferInstanceAs (IsIso ((Mod.tensorLeftMapIso (asIso b)).hom.app (φ.obj N)))
  have : IsIso (Mod.tensorDualToIhom (φ.obj M) (φ.obj N)) :=
    Mod.isIso_tensorDualToIhom_of_iso_biproduct (φ.obj N) e
  have : IsIso (t.inv.app N ≫ φ.map (Mod.tensorDualToIhom M N) ≫ c.hom.app N) := by
    rw [h]
    infer_instance
  have : IsIso (φ.map (Mod.tensorDualToIhom M N) ≫ c.hom.app N) :=
    IsIso.of_isIso_comp_left (t.inv.app N) _
  exact IsIso.of_isIso_comp_right _ (c.hom.app N)

/-- For a lisse ℓ-adic sheaf `M`, the map from tensor with `Mᵛ` to internal hom from `M`
is an isomorphism. -/
theorem IsAdicLisseSheaf.isIso_tensorDualToIhom {M : AdicSheaf ℓ X}
    (hM : IsAdicLisseSheaf M) (N : AdicSheaf ℓ X) : IsIso (Mod.tensorDualToIhom M N) := by
  obtain ⟨R, hR, h⟩ := hM
  obtain ⟨ι, W, f, rfl⟩ := R.exists_eq_ofArrows
  have (i : ι) : WeaklyEtale (f i) :=
    Scheme.proetalePrecoverage_le_precoverage_weaklyEtale _ hR (.mk i)
  refine isIso_of_isIso_adicUpperStar ℓ f hR _ fun i ↦ ?_
  obtain ⟨n, ⟨e⟩⟩ := h (f i) (.mk i)
  exact isIso_upperStar_map_tensorDualToIhom (f i) M N e

end AlgebraicGeometry.ProEtale

namespace AlgebraicGeometry.ProEtaleWeilSheaf

open CategoryTheory.Endofunctor

private lemma eval_tensor_dual_comm {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ C) [F.LaxMonoidal] {P D M A : C}
    (p : F.obj P ⟶ P) (d : F.obj D ⟶ D) (m : F.obj M ⟶ M) (a : F.obj A ⟶ A)
    (e : D ⊗ M ⟶ A) (r : P ⊗ A ⟶ P)
    (he : (d ⊗ₘ m) ≫ e = μ F D M ≫ F.map e ≫ a)
    (hr : (p ⊗ₘ a) ≫ r = μ F P A ≫ F.map r ≫ p) :
    ((p ⊗ₘ d) ⊗ₘ m) ≫ (α_ P D M).hom ≫ P ◁ e ≫ r =
      μ F P D ▷ F.obj M ≫ μ F (P ⊗ D) M ≫
        F.map ((α_ P D M).hom ≫ P ◁ e ≫ r) ≫ p := by
  have ha : p ⊗ₘ (μ F D M ≫ F.map e ≫ a) =
      F.obj P ◁ μ F D M ≫ F.obj P ◁ F.map e ≫ (p ⊗ₘ a) := by
    simp only [tensorHom_def', MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_naturality_assoc, ← id_tensorHom P e, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, he, ha]
  simp only [id_tensorHom, F.map_comp, Category.assoc, hr, associativity_assoc, μ_natural_right_assoc]

private lemma epi_tensorπ {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [HasColimitsOfShape WalkingParallelPair C] {A : C} [MonObj A] [IsCommMonObj A]
    [PreservesColimitsOfShape WalkingParallelPair (tensorLeft A)] (P M : Mod C A) :
    Epi (Mod.tensorπ P M) := by
  let D := ((Mod.tensorLeftDiagram A M).flip.obj P)
  let F := Mod.forget (D := C) A
  let c := F.mapCocone (colimit.cocone D)
  refine ⟨fun _ _ h ↦ (isColimitOfPreserves F (colimit.isColimit D)).hom_ext ?_⟩
  intro j
  change c.ι.app j ≫ _ = c.ι.app j ≫ _
  cases j with
  | one => exact h
  | zero =>
    rw [← c.w WalkingParallelPairHom.left]
    simp only [Category.assoc]
    exact congrArg (_ ≫ ·) h

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X : Scheme.{u}} [X.Over (Spec (.of k))]

omit [Fact (ringChar k ≠ ℓ)] in
private lemma rightAct_str (P : ProEtaleWeilSheaf k ℓ X) :
    let Fr := ProEtale.lowerStar (WeilCoefficients.{u} ℓ)
      (X ↘ Spec (.of k)).geometricGaloisFrobenius.asIso.inv
    (P.str.hom.hom ⊗ₘ (adicConstant k ℓ X).str.hom.hom) ≫ Mod.rightAct P.carrier =
      μ Fr _ _ ≫ Fr.map (Mod.rightAct P.carrier) ≫ P.str.hom.hom := by
  let g := (X ↘ Spec (.of k)).geometricGaloisFrobenius.asIso.inv
  let Fr := ProEtale.lowerStar (WeilCoefficients.{u} ℓ) g
  let A := adicConstantSheaf ℓ (X ↘ Spec (.of k)).geometricFiber
  let a : Fr.obj A ⟶ A := (adicConstant k ℓ X).str.hom.hom
  have ha : a ≫ adicConstantSheafToLowerStar ℓ g = 𝟙 _ :=
    (adicConstantSheafLowerStarIso ℓ (asIso g)).hom_inv_id
  have h := Mod.μ_map_rightAct (G := Fr) (adicConstantSheafToLowerStar ℓ g)
    (fun _ _ ↦ Functor.LaxBraided.braided _ _) P.carrier a ha
  change (P.str.hom.hom ⊗ₘ a) ≫ Mod.rightAct P.carrier =
    μ Fr P.carrier.X A ≫ Fr.map (Mod.rightAct P.carrier) ≫ P.str.hom.hom
  erw [reassoc_of% h, tensorHom_def', Category.assoc, Mod.rightAct_naturality]
  rfl

private lemma whiskerRight_tensor_eval {C : Type*} [Category* C] [MonoidalCategory C]
    {W P Q A B Z : C} (t : W ⟶ P) (q : P ⟶ Q) (s : A ⟶ B) (f : Q ⊗ B ⟶ Z)
    {R : C} (p : W ⟶ R) (v : R ⟶ Q) (h : t ≫ q = p ≫ v) :
    t ▷ A ≫ (q ⊗ₘ s) ≫ f = (p ⊗ₘ s) ≫ v ▷ B ≫ f := by
  calc
    _ = ((t ≫ q) ⊗ₘ s) ≫ f := by
      rw [← tensorHom_id t A, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    _ = _ := by
      rw [h, ← tensorHom_id v B, tensorHom_comp_tensorHom_assoc, Category.comp_id]

private lemma map_whiskerRight_eval {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ C) [F.LaxMonoidal] {P D M T Z Z' : C}
    (t : P ⊗ D ⟶ T) (v : T ⊗ M ⟶ Z) (s : F.obj Z ⟶ Z') :
    (μ F P D ≫ F.map t) ▷ F.obj M ≫ μ F T M ≫ F.map v ≫ s =
      μ F P D ▷ F.obj M ≫ μ F (P ⊗ D) M ≫ F.map (t ▷ M ≫ v) ≫ s := by
  rw [comp_whiskerRight_assoc, μ_natural_left_assoc, ← F.map_comp_assoc]

/-- The tensor-dual map to internal hom is equivariant for Frobenius. -/
private lemma tensorDualToIhom_comm (M : WeilSheaf k ℓ X) (hM : M.IsLisse)
    (P : ProEtaleWeilSheaf k ℓ X) :
    (WeilSheaf.frobeniusPullback k ℓ X).map (Mod.tensorDualToIhom M.obj.carrier P.carrier) ≫
        (ihom k ℓ X M.obj P).str.hom =
      (tensor k ℓ X (M.dual hM).obj P).str.hom ≫
        Mod.tensorDualToIhom M.obj.carrier P.carrier := by
  let D := (M.dual hM).obj
  let T := tensor k ℓ X D P
  let Fr := ProEtale.lowerStar (WeilCoefficients.{u} ℓ)
    (X ↘ Spec (.of k)).geometricGaloisFrobenius.asIso.inv
  let t := Mod.tensorπ P.carrier D.carrier
  let θ := μ Fr P.carrier.X D.carrier.X ≫ Fr.map t
  have ht : θ ≫ T.str.hom.hom = (P.str.hom.hom ⊗ₘ D.str.hom.hom) ≫ t :=
    (tensorπ_str P D).symm
  have : Epi t := epi_tensorπ P.carrier D.carrier
  have : IsIso T.str.hom.hom := isIso_str_hom_hom T
  have : IsIso P.str.hom.hom := isIso_str_hom_hom P
  have : IsIso D.str.hom.hom := isIso_str_hom_hom D
  have : IsIso (P.str.hom.hom ⊗ₘ D.str.hom.hom) :=
    inferInstanceAs (IsIso (tensorIso (asIso P.str.hom.hom) (asIso D.str.hom.hom)).hom)
  have : Epi (θ ≫ T.str.hom.hom) := by rw [ht]; infer_instance
  have : Epi θ := (epi_comp_iff_of_isIso θ T.str.hom.hom).mp inferInstance
  have : Epi (θ ▷ Fr.obj M.obj.carrier.X) :=
    inferInstanceAs (Epi ((tensorRight (Fr.obj M.obj.carrier.X)).map θ))
  apply Mod.hom_ext
  refine map_comp_ihom_str_of_uncurryHom (P := T) (M := M.obj) (N := P) _ ?_
  apply (cancel_epi (θ ▷ Fr.obj M.obj.carrier.X)).mp
  have eval : t ▷ M.obj.carrier.X ≫ Mod.uncurryHom (Mod.tensorDualToIhom M.obj.carrier P.carrier) =
      Mod.tensorDualToIhomAux M.obj.carrier P.carrier := by
    rw [Mod.uncurryHom, ← comp_whiskerRight_assoc]
    exact Mod.tensorπ_tensorDualToIhom_evaluation M.obj.carrier P.carrier
  let s := M.obj.str.hom.hom
  let v := Mod.uncurryHom (Mod.tensorDualToIhom M.obj.carrier P.carrier)
  change θ ▷ Fr.obj M.obj.carrier.X ≫ (T.str.hom.hom ⊗ₘ s) ≫ v =
    θ ▷ Fr.obj M.obj.carrier.X ≫ μ Fr T.carrier.X M.obj.carrier.X ≫ Fr.map v ≫ P.str.hom.hom
  calc
    _ = ((P.str.hom.hom ⊗ₘ D.str.hom.hom) ⊗ₘ s) ≫
          Mod.tensorDualToIhomAux M.obj.carrier P.carrier :=
      (whiskerRight_tensor_eval θ T.str.hom.hom s v _ t ht).trans
        (congrArg (fun f ↦ _ ≫ f) eval)
    _ = μ Fr P.carrier.X D.carrier.X ▷ _ ≫ μ Fr _ M.obj.carrier.X ≫
          Fr.map (Mod.tensorDualToIhomAux M.obj.carrier P.carrier) ≫ P.str.hom.hom :=
      eval_tensor_dual_comm Fr P.str.hom.hom D.str.hom.hom s
        (adicConstant k ℓ X).str.hom.hom
          (Mod.evaluation M.obj.carrier (adicConstant k ℓ X).carrier)
            (Mod.rightAct P.carrier) (WeilSheaf.dual_evaluation_str M hM) (rightAct_str P)
    _ = _ := by
      have h := map_whiskerRight_eval Fr t v P.str.hom.hom
      rw [show t ▷ M.obj.carrier.X ≫ v = _ from eval] at h
      exact h.symm

/-- Tensoring with the dual of a lisse Weil sheaf computes internal hom from that sheaf,
with the canonical Frobenius structure. -/
def tensorDualIhomFunctorIso (M : WeilSheaf k ℓ X) (hM : M.IsLisse) :
    tensorFunctor k ℓ X (M.dual hM).obj ≅ ihomFunctor k ℓ X M.obj :=
  NatIso.ofComponents
    (fun P ↦ IsoAlgebra.isoMk
      (haveI := ProEtale.IsAdicLisseSheaf.isIso_tensorDualToIhom hM P.carrier
       asIso (Mod.tensorDualToIhom M.obj.carrier P.carrier))
      (tensorDualToIhom_comm M hM P))
    (fun f ↦ IsoAlgebra.hom_ext (Mod.tensorDualToIhom_naturality M.obj.carrier f.hom.f))

/-- Tensoring with a lisse Weil sheaf is internal hom from its dual. -/
def tensorIhomDualFunctorIso (M : WeilSheaf k ℓ X) (hM : M.IsLisse) :
    tensorFunctor k ℓ X M.obj ≅ ihomFunctor k ℓ X (M.dual hM).obj := by
  let e := (WeilSheaf.objectProperty k ℓ X).ι.mapIso
    (Classical.choice (WeilSheaf.nonempty_iso_dual_dual M hM))
  exact (nativeTensorBifunctor k ℓ X).mapIso e ≪≫
    tensorDualIhomFunctorIso (M.dual hM) hM.dual

end AlgebraicGeometry.ProEtaleWeilSheaf

namespace AlgebraicGeometry.WeilComplex

open ProEtaleWeilSheaf

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- The native tensor with a lisse Weil sheaf is the functor induced by the exact underived
tensor, after inclusion into the ambient derived category. -/
def tensorLisseCompInclusionIso (M : WeilSheaf k ℓ X) (hM : M.IsLisse) :
    letI : PreservesFiniteLimits (tensorFunctor k ℓ X M.obj) :=
      preservesFiniteLimits_of_natIso (tensorIhomDualFunctorIso M hM).symm
    letI : (tensorFunctor k ℓ X M.obj).IsLeftAdjoint :=
      (tensorIhomAdjunction k ℓ X M.obj).isLeftAdjoint
    letI : (tensorFunctor k ℓ X M.obj).Additive :=
      (tensorIhomAdjunction k ℓ X M.obj).left_adjoint_additive
    WeilComplex.tensorLisse M hM ⋙ (WeilComplex.objectProperty k ℓ X).ι ≅
      (WeilComplex.objectProperty k ℓ X).ι ⋙ (tensorFunctor k ℓ X M.obj).mapDerivedCategory := by
  letI := preservesFiniteLimits_of_natIso (tensorIhomDualFunctorIso M hM).symm
  letI := (tensorIhomAdjunction k ℓ X M.obj).isLeftAdjoint
  letI := (tensorIhomAdjunction k ℓ X M.obj).left_adjoint_additive
  letI := preservesFiniteColimits_ihomFunctor (M.dual hM).obj hM.dual
  exact WeilComplex.ihomLisseCompιIso _ hM.dual ≪≫ Functor.isoWhiskerLeft _
    (Functor.rightDerivedFunctorIsoMapDerivedCategory _ ≪≫
      Functor.mapDerivedCategoryNatIso (tensorIhomDualFunctorIso M hM).symm)

end AlgebraicGeometry.WeilComplex

