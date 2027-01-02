import Langlands.Endoscopy.Weighted.ModelOverDisc

/-! # The group comparison induced by a Laurent expansion -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Counting
open ValuativeRel
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Endoscopy.Weighted.CompletedLoops
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel
  Langlands.Henniart.Laumon.laurentSeriesAlgebra seriesTower

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω]
  {A E : Type u} [CommRing A] [IsDomain A] [Field E] [Algebra A E] [IsFractionRing A E]
  (d : DiscSquare A E (PowerSeries Ω) (LaurentSeries Ω))
  {L : Type u} [Field L] [Algebra (LaurentSeries K) L] [ValuativeRel L]
  (e : L ≃ₐ[LaurentSeries K] LaurentSeries Ω)
  (he : ∀ z, e z ∈ Set.range (algebraMap ↥𝒪[LaurentSeries Ω] (LaurentSeries Ω)) ↔
    z ∈ Set.range (algebraMap ↥𝒪[L] L))

local notation "F₀" => LaurentSeries K
local notation "S₀" => PowerSeries K
local notation "R₀" => ↥𝒪[F₀]
local notation "s₀" => d.trans (expansionSquare Ω e.toRingEquiv he)
local notation "r₀" => d.disc.hom ≫ Spec.algebraMap (PowerSeries K) (PowerSeries Ω)

omit [IsDomain A] [IsFractionRing A E] in
theorem expansion_over : Spec.algebraMap A E ≫ (r₀) =
    ((s₀).puncture.hom ≫ Spec.algebraMap F₀ L) ≫ Spec.algebraMap S₀ F₀ := by
  have h : (expansionSquare Ω e.toRingEquiv he).puncture.hom ≫ Spec.algebraMap F₀ L =
      Spec.algebraMap F₀ (LaurentSeries Ω) := by
    rw [expansionSquare_puncture, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
    congr 1
    ext x : 2
    exact e.commutes x
  have hu : Spec.algebraMap F₀ (LaurentSeries Ω) ≫ Spec.algebraMap S₀ F₀ =
      Spec.algebraMap S₀ (LaurentSeries Ω) := by
    rw [Spec.algebraMap, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
    congr 1
    ext x : 2
    exact (IsScalarTower.algebraMap_apply S₀ F₀ (LaurentSeries Ω) x).symm
  change _ = ((d.puncture.hom ≫ (expansionSquare Ω e.toRingEquiv he).puncture.hom) ≫ _) ≫ _
  rw [← Category.assoc, d.comm, Category.assoc, Category.assoc d.puncture.hom
    (expansionSquare Ω e.toRingEquiv he).puncture.hom, h, Category.assoc, hu]
  rw [Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
  rfl

omit [Algebra K Ω] in
private theorem series_over : Spec.algebraMap S₀ F₀ ≫ (seriesSquare K).disc.hom =
    Spec.algebraMap R₀ F₀ := (seriesSquare K).comm.trans (Category.id_comp _)

variable [ValuativeExtension (LaurentSeries K) L]
  {G : GroupScheme (Spec (.of (LaurentSeries K)))}
  (M : IntegralModel ↥𝒪[LaurentSeries K] (LaurentSeries K) G)
  {H : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K))))}
  [Flat H.X.hom]
  (i : G ≅ (baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).obj H)
  (j : H.X.left ⟶ M.group.X.left) (hj : intoModel i ≫ j = intoModel M.genericIso.symm)
  {U : Over (Spec (.of A))}
  (p : (Over.map (d.disc.hom ≫ Spec.algebraMap (PowerSeries K) (PowerSeries Ω))).obj U ⟶ H.X)

private local instance : (ValuativeRel.valuation (LaurentSeries K)).HasExtension
    (ValuativeRel.valuation L) := by
  constructor
  intro a b
  change ValuativeRel.valuation F₀ a ≤ ValuativeRel.valuation F₀ b ↔
    ValuativeRel.valuation L (algebraMap F₀ L a) ≤ ValuativeRel.valuation L (algebraMap F₀ L b)
  simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]

/-- The model morphism over the corrected Laurent disc. -/
def laurentModel : (Over.map (s₀).disc.hom).obj U ⟶ (M.baseChangeValued L).group.X :=
  changedModel M i j hj (seriesSquare K).disc.hom (series_over K) s₀ (r₀)
    (expansion_over K Ω d e he) p

/-- A point that projects to the given Laurent expansion over the corrected
puncture maps to the actual generic point of the integral model. -/
theorem laurentModel_point (g : rationalPoints (baseChanged F₀ L G)) (a : ringTest A E ⟶ U)
    (ha : a.left ≫ p.left = d.puncture.hom ≫ (branchPoints K Ω i e g).left) :
    (Over.map (s₀).disc.hom).map a ≫ laurentModel K Ω d e he M i j hj p =
      (s₀).overPuncture.hom ≫ groupPoint (M.baseChangeValued L) g := by
  refine changedModel_point M i j hj (seriesSquare K).disc.hom (series_over K) s₀ (r₀)
    (expansion_over K Ω d e he) p g a ?_
  rw [ha, Category.assoc]
  change _ = (d.puncture.hom ≫ (expansionSquare Ω e.toRingEquiv he).puncture.hom) ≫ _
  rw [expansionSquare_puncture, Category.assoc]
  exact congrArg (d.puncture.hom ≫ ·) (genericPoints_model M i j hj e g)

end Langlands.Endoscopy.Weighted.CompletedLoops
