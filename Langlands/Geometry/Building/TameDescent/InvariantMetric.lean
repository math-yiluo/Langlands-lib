import Langlands.Geometry.Building.TameDescent.ApartmentMetric
import Langlands.Geometry.Building.TameDescent.GaloisAction
import Mathlib.Analysis.Normed.Lp.PiLp

/-! # A building metric invariant under a finite semilinear action -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ENNReal
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.Geometry.Metric.KP

namespace Langlands.Geometry.Building

attribute [local instance] ValuationBuildingData.metricRootFintype
  RootTranslationMetric.normedAddCommGroup RootTranslationMetric.normedSpace
  ValuationBuildingData.apartmentMetricSpace ValuationBuildingData.apartmentNormedAddTorsor

private theorem sq_dist_piLp {Γ X : Type*} [Fintype Γ] [MetricSpace X]
    (x y : PiLp 2 (fun _ : Γ => X)) :
    dist x y ^ 2 = ∑ σ : Γ, dist (x σ) (y σ) ^ 2 := by
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [PiLp.dist_eq_sum (by rw [htwo]; norm_num), htwo]
  simp_rw [Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

namespace ValuationBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {B : ValuationBuildingData G} (R : B.MetricRealization)
  (hR : ∀ g, letI := R.metric; Isometry (B.translatedApartmentMap g))

include hR in
private theorem continuous_of_equivariantBuildingIso
    (hcommon : ∀ x y, Nonempty (B.PairApartmentPresentation x y))
    (φ : rationalPoints G →* rationalPoints G) (f : Equiv.Perm B.ReducedBuilding)
    (hf : B.IsEquivariantBuildingIso B φ f) :
    letI := R.metric; Continuous f := by
  let := R.metric
  let := R.isometric
  obtain ⟨k, a, ha⟩ := hf.1.exists_affineEquiv 1
  simp only [translatedApartmentMap_one] at ha
  let := RootTranslationMetric.finiteDimensional B.i
  let T := LinearMap.toContinuousLinearMap a.linear.toLinearMap
  apply (LipschitzWith.of_dist_le_mul (K := ‖T‖₊) ?_).continuous
  intro x y
  obtain ⟨⟨g, p, q, rfl, rfl⟩⟩ := hcommon x y
  change dist (f (g • B.apartmentMap p)) (f (g • B.apartmentMap q)) ≤
    ‖T‖ * dist (B.translatedApartmentMap g p) (B.translatedApartmentMap g q)
  rw [hf.2, hf.2, (isometry_smul B.ReducedBuilding (φ g)).dist_eq, ha, ha,
    (hR k).dist_eq, (hR g).dist_eq, dist_eq_norm_vsub (TranslationSpace B.i),
    dist_eq_norm_vsub (TranslationSpace B.i)]
  have haV : T (p -ᵥ q) = a p -ᵥ a q :=
    a.toAffineMap.linear_apply_vsub p q
  rw [← haV]
  exact T.le_opNorm _

include hR in
private theorem isNPCMidpoint_translatedApartmentMap_midpoint
    (g : rationalPoints G) (p q : B.Apartment) :
    letI := R.metric
    IsNPCMidpoint (B.translatedApartmentMap g p) (B.translatedApartmentMap g q)
      (B.translatedApartmentMap g (midpoint ℝ p q)) := by
  let := R.metric
  obtain ⟨m, hm⟩ := R.nonpositivelyCurved
    (B.translatedApartmentMap g p) (B.translatedApartmentMap g q)
  have hl : dist (B.translatedApartmentMap g p)
      (B.translatedApartmentMap g (midpoint ℝ p q)) =
      dist (B.translatedApartmentMap g p) (B.translatedApartmentMap g q) / 2 := by
    rw [(hR g).dist_eq, (hR g).dist_eq, dist_left_midpoint]
    norm_num [Real.norm_eq_abs, div_eq_inv_mul]
  have hr : dist (B.translatedApartmentMap g (midpoint ℝ p q))
      (B.translatedApartmentMap g q) =
      dist (B.translatedApartmentMap g p) (B.translatedApartmentMap g q) / 2 := by
    rw [(hR g).dist_eq, (hR g).dist_eq, dist_midpoint_right]
    norm_num [Real.norm_eq_abs, div_eq_inv_mul]
  have he := eq_of_dist_eq_of_dist_add_eq R.nonpositivelyCurved
    (hl.trans hm.dist_left.symm) (hr.trans (hm.dist_right.symm.trans (dist_comm _ _)))
    (by rw [hl, hr]; ring)
  rwa [he]

end ValuationBuildingData

namespace KPBuildingAssignment

variable {𝔅 : KPBuildingAssignment.{u}} {F : Type u}
  [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {hG : IsConnectedReductive G}

private def metricRealizationOfOrbit {B : ValuationBuildingData G} {P : Type*}
    [mP : MetricSpace P] [CompleteSpace P]
    (hB : B.HasBoundedOpenStabilizers)
    (orbit : B.ReducedBuilding → P) (hinj : Function.Injective orbit)
    (hClosed : IsClosed (Set.range orbit))
    (hmid : ∀ x y, ∃ m, IsNPCMidpoint (orbit x) (orbit y) (orbit m))
    (hsmul : ∀ (g : rationalPoints G) x y,
      dist (orbit (g • x)) (orbit (g • y)) = dist (orbit x) (orbit y)) :
    B.MetricRealization := by
  letI : MetricSpace B.ReducedBuilding := MetricSpace.induced orbit hinj mP
  have ho : Isometry orbit := Isometry.of_dist_eq fun _ _ => rfl
  letI : CompleteSpace B.ReducedBuilding :=
    ho.isUniformInducing.completeSpace hClosed.isComplete
  exact
    { nonpositivelyCurved := by
        intro x y
        obtain ⟨m, hm⟩ := hmid x y
        exact ⟨m, fun z => hm (orbit z)⟩
      isometric := ⟨fun g => Isometry.of_dist_eq (hsmul g)⟩
      continuous_orbit := B.continuous_orbit_of_hasBoundedOpenStabilizers hB }

set_option maxHeartbeats 1500000 in
/-- The orbit map into the finite `ℓ²` product of root metrics induces a complete NPC
metric invariant under the finite group and the given rational-point action. -/
def IsAvailableFor.finiteActionMetricRealization (h : 𝔅.IsAvailableFor F G hG)
    {Γ : Type v} [Group Γ] [Fintype Γ]
    (ρ : Γ →* Equiv.Perm (𝔅.building F G hG))
    (φ : Γ → rationalPoints G →* rationalPoints G)
    (hρ : ∀ σ, (𝔅.buildingData F G hG).IsEquivariantBuildingIso
      (𝔅.buildingData F G hG) (φ σ) (ρ σ)) :
    {R : (𝔅.buildingData F G hG).MetricRealization //
      ∀ σ, letI := R.metric; Isometry (ρ σ)} := by
  let B := 𝔅.buildingData F G hG
  let R := h.rootMetricRealization
  letI := R.1.metric
  letI := R.1.complete
  letI := R.1.isometric
  let hcommon := B.nonempty_pairApartmentPresentation (𝔅.datum F G hG).realization
    h.existenceOfBuilding.building.isBuilding
  let P := PiLp 2 (fun _ : Γ => B.ReducedBuilding)
  letI productMetric : MetricSpace P :=
    inferInstanceAs (MetricSpace (PiLp 2 fun _ : Γ => B.ReducedBuilding))
  let productComplete : @CompleteSpace P productMetric.toUniformSpace :=
    inferInstanceAs (CompleteSpace (PiLp 2 fun _ : Γ => B.ReducedBuilding))
  let orbit (x : B.ReducedBuilding) : P := WithLp.toLp 2 (fun σ => ρ σ x)
  let proj (σ : Γ) (y : P) := y σ
  have hd (x y : P) : dist x y ^ 2 = ∑ σ : Γ, dist (proj σ x) (proj σ y) ^ 2 :=
    sq_dist_piLp x y
  have hproj (σ : Γ) : Continuous (proj σ) :=
    (continuous_apply σ).comp (PiLp.continuous_ofLp 2 (fun _ : Γ => B.ReducedBuilding))
  have horbit (x : B.ReducedBuilding) : proj 1 (orbit x) = x := by
    change ρ 1 x = x
    rw [map_one]
    rfl
  have hinj : Function.Injective orbit := fun x y hxy =>
    (horbit x).symm.trans ((congrArg (proj 1) hxy).trans (horbit y))
  have hRange : Set.range orbit = ⋂ σ, {y : P | proj σ y = ρ σ (proj 1 y)} := by
    ext y
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩ σ
      rw [horbit x]
    · intro hy
      refine ⟨proj 1 y, ?_⟩
      apply (WithLp.equiv 2 (Γ → B.ReducedBuilding)).injective
      funext σ
      exact (hy σ).symm
  have hClosed : IsClosed (Set.range orbit) := by
    rw [hRange]
    apply isClosed_iInter
    intro σ
    have hc := ValuationBuildingData.continuous_of_equivariantBuildingIso
      R.1 R.2 hcommon (φ σ) (ρ σ) (hρ σ)
    exact isClosed_eq (hproj σ) (hc.comp (hproj 1))
  have hmid : ∀ x y : B.ReducedBuilding, ∃ m : B.ReducedBuilding,
      IsNPCMidpoint (orbit x) (orbit y) (orbit m) := by
    intro x y
    obtain ⟨⟨g, p, q, rfl, rfl⟩⟩ := hcommon x y
    refine ⟨B.translatedApartmentMap g (midpoint ℝ p q), fun z => ?_⟩
    simp_rw [hd, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro σ _
    obtain ⟨k, a, ha⟩ := (hρ σ).1.exists_affineEquiv g
    change 2 * dist (ρ σ (B.translatedApartmentMap g (midpoint ℝ p q))) (proj σ z) ^ 2 +
      (1 / 2) * dist (ρ σ (B.translatedApartmentMap g p))
        (ρ σ (B.translatedApartmentMap g q)) ^ 2 ≤
      dist (ρ σ (B.translatedApartmentMap g p)) (proj σ z) ^ 2 +
        dist (ρ σ (B.translatedApartmentMap g q)) (proj σ z) ^ 2
    have hm := (ha (midpoint ℝ p q)).trans
      (congrArg (B.translatedApartmentMap k) (a.map_midpoint p q))
    rw [hm, ha p, ha q]
    exact ValuationBuildingData.isNPCMidpoint_translatedApartmentMap_midpoint
      R.1 R.2 k (a p) (a q) (proj σ z)
  have hsmul (g : rationalPoints G) (x y : B.ReducedBuilding) :
      dist (orbit (g • x)) (orbit (g • y)) = dist (orbit x) (orbit y) := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [hd, hd]
    apply Finset.sum_congr rfl
    intro σ _
    change dist (ρ σ (g • x)) (ρ σ (g • y)) ^ 2 = dist (ρ σ x) (ρ σ y) ^ 2
    rw [(hρ σ).2, (hρ σ).2, (isometry_smul B.ReducedBuilding (φ σ g)).dist_eq]
  have hperm (σ : Γ) (x y : B.ReducedBuilding) :
      dist (orbit (ρ σ x)) (orbit (ρ σ y)) = dist (orbit x) (orbit y) := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [hd, hd]
    refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ (fun τ => ?_)
    change dist (ρ τ (ρ σ x)) (ρ τ (ρ σ y)) ^ 2 =
      dist (ρ (τ * σ) x) (ρ (τ * σ) y) ^ 2
    rw [map_mul]
    rfl
  letI : @CompleteSpace P productMetric.toUniformSpace := productComplete
  let R' := metricRealizationOfOrbit (mP := productMetric)
    h.boundedSubgroups orbit hinj hClosed hmid hsmul
  exact ⟨R', fun σ => @Isometry.of_dist_eq _ _ R'.metric.toPseudoMetricSpace
    R'.metric.toPseudoMetricSpace _ (hperm σ)⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Every finite Galois building action admits an invariant metric realization. -/
theorem exists_galoisInvariantMetric (h : 𝔅.IsValid)
    {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    (ρ : (L ≃ₐ[F] L) →* Equiv.Perm (𝔅.baseChangeBuilding F L G hG))
    (hρ : 𝔅.IsGaloisBuildingAction F L G hG ρ) :
    ∃ R : (𝔅.baseChangeBuildingData F L G hG).MetricRealization,
      ∀ σ, letI := R.metric; Isometry (ρ σ) := by
  let := Fintype.ofFinite (L ≃ₐ[F] L)
  let R := (h L (baseChanged F L G) (isConnectedReductive_baseChanged F L G hG))
    |>.finiteActionMetricRealization ρ (fun σ => (rationalConjugate F L G σ).toMonoidHom) hρ
  exact ⟨R.1, R.2⟩

end KPBuildingAssignment

end Langlands.Geometry.Building
