import Langlands.Geometry.EtaleTorsorInverseImageTrace
import Langlands.Cohomology.RightDerivedAdditive

/-! # Trace maps with a reverse coefficient map along a finite geometric étale torsor -/

noncomputable section

universe u wX wY wR

namespace Langlands.Geometry.EtaleTorsorTrace

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open Langlands.Cohomology Langlands.Shimura.Coefficients Langlands.Geometry.EtalePullback
open EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {X : Scheme.{u}} {Γ : Type u} [Group Γ] (P : Action X.Etale Γ)
variable (R : Type u) [CommRing R] [Fintype Γ] (hP : IsFiniteGeometricTorsor X P)

/-- Étale cohomology in a fixed degree is an additive functor of the coefficient sheaf. -/
theorem cohomology_additive' (Y : Scheme.{u}) (q : ℕ) : (cohomology Y R q).Additive :=
  inferInstanceAs ((sections Y R).rightDerived q).Additive

variable [HasDerivedCategory.{wX} (ModuleSheaf X R)]
  [HasDerivedCategory.{wY} (ModuleSheaf P.V.left R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

/-- The trace with a reverse coefficient map: for a map `π` equal to the projection of the torsor,
a sheaf `F` on the base and a map `δ : G ⟶ π^* F` of sheaves on the total scheme, the cohomology
of `δ` followed by the trace `H^q(π^* F) ⟶ H^q(F)`. -/
def stageTrace (q : ℕ) {π : P.V.left ⟶ X} (e : π = proj P) (F : ModuleSheaf X R)
    {G : ModuleSheaf P.V.left R} (δ : G ⟶ (inverseImage π R).obj F) :
    (cohomology P.V.left R q).obj G ⟶ (cohomology X R q).obj F :=
  (cohomology P.V.left R q).map (δ ≫ (inverseImageCongr R e).hom.app F) ≫
    (inverseImageTrace P R hP q).app F

/-- If `A : π^* F ⟶ G` followed by `δ` is `N`, cohomological pullback with coefficient map `A`
followed by the trace with reverse coefficient map `δ` is `N` times the order of the group. -/
theorem pullback_stageTrace (q : ℕ) {π : P.V.left ⟶ X} (e : π = proj P) (F : ModuleSheaf X R)
    {G : ModuleSheaf P.V.left R} (A : (inverseImage π R).obj F ⟶ G)
    (δ : G ⟶ (inverseImage π R).obj F) (N : ℕ) (hAδ : A ≫ δ = N • 𝟙 _) :
    cohomologyPullbackWithCoefficients π R q A ≫ stageTrace P R hP q e F δ =
      (N * Fintype.card Γ) • 𝟙 _ := by
  have := cohomology_additive' R P.V.left q
  subst e
  simp only [stageTrace, cohomologyPullbackWithCoefficients, inverseImageCongr_refl,
    Iso.refl_hom, NatTrans.id_app, Category.comp_id, Category.assoc]
  rw [← (cohomology P.V.left R q).map_comp_assoc, hAδ, Functor.map_nsmul,
    CategoryTheory.Functor.map_id, Preadditive.nsmul_comp, Category.id_comp,
    Preadditive.comp_nsmul, cohomologyPullback_inverseImageTrace, smul_smul]

/-- The trace with reverse coefficient map `δ` followed by cohomological pullback with
coefficient map `A` is the sum over the group of the pullbacks along the deck transformations
`σ_γ`, with coefficient maps `σ_γ^* δ`, the identification `σ_γ^* π^* F ≅ π^* F` and `A`. -/
theorem stageTrace_pullback (q : ℕ) {π : P.V.left ⟶ X} (e : π = proj P) (F : ModuleSheaf X R)
    {G : ModuleSheaf P.V.left R} (A : (inverseImage π R).obj F ⟶ G)
    (δ : G ⟶ (inverseImage π R).obj F) :
    stageTrace P R hP q e F δ ≫ cohomologyPullbackWithCoefficients π R q A =
      ∑ γ : Γ, cohomologyPullbackWithCoefficients (deck P γ) R q
        ((inverseImage (deck P γ) R).map (δ ≫ (inverseImageCongr R e).hom.app F) ≫
          deckInverseImage P R γ F ≫ (inverseImageCongr R e).inv.app F ≫ A) := by
  have := cohomology_additive' R P.V.left q
  subst e
  simp only [stageTrace, cohomologyPullbackWithCoefficients, inverseImageCongr_refl,
    Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.comp_id, Category.id_comp,
    Category.assoc]
  rw [reassoc_of% inverseImageTrace_cohomologyPullback, Preadditive.sum_comp,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [cohomologyPullbackWithCoefficients, Category.assoc,
    cohomologyPullback_naturality_assoc, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, ← Category.assoc ((cohomology P.V.left R q).map _)]

omit [Fintype Γ] [HasDerivedCategory.{wX} (ModuleSheaf X R)] in
/-- A summand of `stageTrace_pullback`, multiplied by `c`, is the pullback along a map `σ` equal
to the deck transformation with a coefficient map `B`, provided `c • B` is `c` times the
coefficient map `σ^* δ` followed by the comparison `σ^* π^* F ≅ π^* F` of `σ ≫ π = π` and `A`. -/
theorem stageTrace_summand_eq (q : ℕ) {π : P.V.left ⟶ X} (e : π = proj P)
    (F : ModuleSheaf X R) {G : ModuleSheaf P.V.left R} (A : (inverseImage π R).obj F ⟶ G)
    (δ : G ⟶ (inverseImage π R).obj F) (γ : Γ) {σ : P.V.left ⟶ P.V.left}
    (eσ : deck P γ = σ) (hσ : σ ≫ π = π) (B : (inverseImage σ R).obj G ⟶ G) (c : ℕ)
    (hB : c • B = c • ((inverseImage σ R).map δ ≫ (inverseImageComp R π σ).hom.app F ≫
      (inverseImageCongr R hσ).hom.app F ≫ A)) :
    c • cohomologyPullbackWithCoefficients (deck P γ) R q
        ((inverseImage (deck P γ) R).map (δ ≫ (inverseImageCongr R e).hom.app F) ≫
          deckInverseImage P R γ F ≫ (inverseImageCongr R e).inv.app F ≫ A) =
      c • cohomologyPullbackWithCoefficients σ R q B := by
  have := cohomology_additive' R P.V.left q
  subst e eσ
  simp only [cohomologyPullbackWithCoefficients, ← Preadditive.comp_nsmul, ← Functor.map_nsmul]
  rw [hB]
  congr 3
  simp only [inverseImageCongr_refl, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.comp_id, Category.id_comp, deckInverseImage, Category.assoc]
  rfl

end Langlands.Geometry.EtaleTorsorTrace
