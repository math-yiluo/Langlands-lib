import Langlands.Representation.Archimedean.CoverJacquetFrobeniusAdjoint
import Langlands.Representation.Archimedean.CoverInductionCompactPairing
import Langlands.Representation.Archimedean.CoverMinimalInducedLieAction
import Langlands.Representation.Archimedean.HolomorphicFamilyCasselmanWallachStatement
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Infinitesimal equivariance of the covered Frobenius adjoint -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Function Filter Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Multiplicative Set
open scoped ContDiff Manifold InnerProductSpace TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem hasDerivAt_integral_compact {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsFiniteMeasure ν]
    {f f' : ℝ → K → ℂ} (hf : Continuous (uncurry f)) (hf' : Continuous (uncurry f'))
    (hd : ∀ t k, HasDerivAt (fun s => f s k) (f' t k) t) :
    HasDerivAt (fun t => ∫ k, f t k ∂ν) (∫ k, f' 0 k ∂ν) 0 := by
  have hc (t : ℝ) : Continuous (f t) := hf.comp (continuous_const.prodMk continuous_id)
  have hc' (t : ℝ) : Continuous (f' t) := hf'.comp (continuous_const.prodMk continuous_id)
  obtain ⟨B, hB⟩ :=
    ((isCompact_closedBall (0 : ℝ) 1).prod (isCompact_univ (X := K))).exists_bound_of_continuousOn
      hf'.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds 0 one_pos)
    (Eventually.of_forall fun t => (hc t).aestronglyMeasurable)
    ((hc 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hc' 0).aestronglyMeasurable
    (Eventually.of_forall fun k t ht => hB (t, k) ⟨ht, mem_univ _⟩)
    (integrable_const B)
    (Eventually.of_forall fun k t _ => hd t k)).2

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* G} {hp : IsFiniteCentralCover p}
  {π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p)}
  {P : ParabolicPair R} (d : CoverJacquetEigenquotient R p hp π P)
  [MeasurableSpace E] [BorelSpace E]
  (ν : Measure (R.coverMaximalCompact p)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure E) [μ.IsHaarMeasure] (hP : IsMinimalParabolicPair P)

local notation "K" => R.coverMaximalCompact p
local notation "V" => (R.coverCompactFinitePart p hp π : Type _)
local notation "j" => R.coverCompactFiniteInclusion p hp π
local notation "D" => R.coverCompactFiniteLieAction p hp π
local notation "W" => (inducedFamilyKFinite p P d.inducing.action : Type _)
local notation "B" => d.frobeniusCompactFinite ν μ hP
local notation "A" => d.frobeniusAdjoint ν μ hP
local notation "ξ" => P.hermitianDualExponent d.normalizedExponent
local notation "L" => minimalCoverInducedCompactLieOperator p P hp d.inducing.action hP ξ

omit [IsTopologicalGroup E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasDerivAt_leftCurve {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (Y : R.lieAlgebra) {f f' : E → U}
    (hf : ∀ g, HasDerivAt (fun s : ℝ => f (R.coverOneParameter p Y (ofAdd s) * g)) (f' g) 0)
    (t : ℝ) (g : E) :
    HasDerivAt (fun s : ℝ => f (R.coverOneParameter p Y (ofAdd s) * g))
      (f' (R.coverOneParameter p Y (ofAdd t) * g)) t := by
  let γ := R.coverOneParameter p Y
  have h := hf (γ (ofAdd t) * g)
  change HasDerivAt (fun s : ℝ => f (γ (ofAdd s) * (γ (ofAdd t) * g)))
    (f' (γ (ofAdd t) * g)) 0 at h
  rw [← sub_self t] at h
  have he (s : ℝ) : γ (ofAdd (s - t)) * (γ (ofAdd t) * g) = γ (ofAdd s) * g := by
    rw [← mul_assoc, ← map_mul]
    change γ (ofAdd (s - t + t)) * g = _
    rw [sub_add_cancel]
  simpa only [comp_def, he] using h.comp_sub_const t t

set_option maxHeartbeats 700000 in
private theorem compactPairing_lie_add_eq_zero (hR : R.IsInnerType) (X : R.lieAlgebra)
    (w : W) (v : V) :
    (∫ k : K, ⟪w.val k, (B (D (1 ⊗ₜ[ℝ] X) v)).val k⟫_ℂ ∂ν) +
      (∫ k : K, ⟪(L X w).val k, (B v).val k⟫_ℂ ∂ν) = 0 := by
  let : T2Space G := R.t2Space
  let : T2Space E := hp.t2Space
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  let e := minimalCoverInducedCompactRestrictionEquiv p P hp d.inducing.action hP ξ
  let F := e.symm w.val
  let F' := coverInducedSectionLeftDerivative p P d.inducing.action (hp := hp) (-X) F
  let J := d.frobeniusSectionAt ν μ hP d.normalizedExponent v
  let J' := d.frobeniusSectionAt ν μ hP d.normalizedExponent (D (1 ⊗ₜ[ℝ] X) v)
  let γ (t : ℝ) := R.coverOneParameter p (-X) (ofAdd t)
  have hγ : Continuous γ := by
    simpa only [γ, R.coverOneParameter_apply p hp, comp_def, Pi.smul_apply', id_eq] using
      (R.continuous_coverExp p hp).comp (continuous_id.smul (continuous_const (y := -X)))
  have hγ₀ : γ 0 = 1 := by simp [γ]
  have hF : Continuous F.val := (sectionRightWord_spec p P d.inducing.action F).1 []
  have hF' : Continuous F'.val := (sectionRightWord_spec p P d.inducing.action F').1 []
  have hJ : Continuous J.val := (sectionRightWord_spec p P d.inducing.action J).1 []
  have hJ' : Continuous J'.val := (sectionRightWord_spec p P d.inducing.action J').1 []
  have hdF (g : E) : HasDerivAt (fun t => F.val (γ t * g)) (F'.val g) 0 :=
    hasDerivAt_coverInducedSectionLeftDerivative p P d.inducing.action (hp := hp) (-X) F g
  have hdJ (g : E) : HasDerivAt (fun t => J.val (γ t * g)) (J'.val g) 0 := by
    simpa only [γ, R.coverOneParameter_apply p hp, smul_neg, R.coverExp_neg p hp]
      using d.hasDerivAt_frobeniusSection ν μ hP v X g
  let c (t : ℝ) (k : K) := γ t * (k : E)
  have hc : Continuous (uncurry c) :=
    (hγ.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  let f (t : ℝ) (k : K) := ⟪F.val (c t k), J.val (c t k)⟫_ℂ
  let f' (t : ℝ) (k : K) := ⟪F.val (c t k), J'.val (c t k)⟫_ℂ +
    ⟪F'.val (c t k), J.val (c t k)⟫_ℂ
  have hf : Continuous (uncurry f) := (hF.comp hc).inner (hJ.comp hc)
  have hf' : Continuous (uncurry f') :=
    ((hF.comp hc).inner (hJ'.comp hc)).add ((hF'.comp hc).inner (hJ.comp hc))
  have hd (t : ℝ) (k : K) : HasDerivAt (fun s => f s k) (f' t k) t :=
    (hasDerivAt_leftCurve (-X) hdF t k).inner ℂ (hasDerivAt_leftCurve (-X) hdJ t k)
  have h := hasDerivAt_integral_compact ν hf hf' hd
  have hparam : P.hermitianDualExponent ξ = d.normalizedExponent := by
    apply LinearMap.ext
    intro H
    change (P.hermitianDualExponent ξ) H = d.normalizedExponent H
    simp [ParabolicPair.hermitianDualExponent_apply]
  let Jdual : P.inducedSmooth p d.inducing.action (P.hermitianDualExponent ξ) :=
    ⟨J.val, by rw [hparam]; exact J.property⟩
  have hconst (t : ℝ) : (∫ k, f t k ∂ν) = ParabolicPair.coverCompactHermitianPairing p ν F.val J.val :=
    P.coverCompactHermitianPairing_translate p hp ν hR d.inducing.action d.inducing_unitary
      ξ F Jdual hF hJ (γ t)
  have hzero := h.unique ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq
    (Eventually.of_forall hconst))
  have hsum : (∫ k : K, ⟪F.val k, J'.val k⟫_ℂ + ⟪F'.val k, J.val k⟫_ℂ ∂ν) = 0 := by
    simpa only [f', c, hγ₀, one_mul] using hzero
  have hintegrable {u z : E → d.inducing.Space} (hu : Continuous u) (hz : Continuous z) :
      Integrable (fun k : K => ⟪u k, z k⟫_ℂ) ν := by
    have hc : Continuous (fun k : K => ⟪u k, z k⟫_ℂ) :=
      (hu.comp continuous_subtype_val).inner (hz.comp continuous_subtype_val)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add (hintegrable hF hJ') (hintegrable hF' hJ)] at hsum
  simpa only [F, e, F', J, J', d.frobeniusSectionAt_compact, d.frobeniusCompactFinite_apply,
    minimalCoverInducedCompactRestrictionEquiv_symm_apply,
    ← minimalCoverInducedCompactLieOperator_apply] using hsum

omit [MeasurableSpace E] [BorelSpace E] in
private theorem inner_lie_add_eq_zero (X : R.lieAlgebra) (u v : V) :
    ⟪j u, j (D (1 ⊗ₜ[ℝ] X) v)⟫_ℂ + ⟪j (D (1 ⊗ₜ[ℝ] X) u), j v⟫_ℂ = 0 := by
  let := R.coverChartedSpace p hp
  have hd (w : V) := R.hasDerivAt_coverExp_orbit p hp π.action (j w) X 0 w.val.property
  simp only [zero_smul, R.coverExp_zero p hp, map_one, one_apply_eq_self,
    ← R.coverCompactFiniteLieAction_real p hp π] at hd
  have h := (hd u).inner ℂ (hd v)
  have hc := (hasDerivAt_const (0 : ℝ) ⟪j u, j v⟫_ℂ).congr_of_eventuallyEq
    (Eventually.of_forall fun t => π.unitary (R.coverExp p (t • X)) (j u) (j v))
  simpa only [zero_smul, R.coverExp_zero p hp, map_one, one_apply_eq_self] using h.unique hc

/-- The Frobenius adjoint intertwines the real infinitesimal action in the
Hermitian-dual minimal principal series with the action on the unitary module. -/
theorem frobeniusAdjoint_lie (hR : R.IsInnerType) (X : R.lieAlgebra) (w : W) :
    A (L X w) = D (1 ⊗ₜ[ℝ] X) (A w) := by
  have he (v : V) : ⟪j (A (L X w)), j v⟫_ℂ = ⟪j (D (1 ⊗ₜ[ℝ] X) (A w)), j v⟫_ℂ := by
    have hs := d.compactPairing_lie_add_eq_zero ν μ hP hR X w v
    rw [← d.inner_frobeniusAdjoint ν μ hP, ← d.inner_frobeniusAdjoint ν μ hP] at hs
    exact add_left_cancel (hs.trans (inner_lie_add_eq_zero X (A w) v).symm)
  let u := A (L X w)
  let z := D (1 ⊗ₜ[ℝ] X) (A w)
  have hd : ⟪j u, j (u - z)⟫_ℂ = ⟪j z, j (u - z)⟫_ℂ := he (u - z)
  have hz : ⟪j (u - z), j (u - z)⟫_ℂ = 0 := by
    rw [map_sub j u z, inner_sub_left, sub_eq_zero]
    rw [map_sub] at hd
    exact hd
  have hj : j u - j z = 0 := by
    rw [← map_sub]
    exact inner_self_eq_zero.mp hz
  exact Subtype.ext (Subtype.ext (sub_eq_zero.mp hj))

/-- The compact-finite adjoint with values in the derivative-topology model
of smooth vectors. -/
def frobeniusAdjointSmooth :
    letI := R.coverChartedSpace p hp
    letI := R.lieGroup_cover p hp ∞
    W →ₗ[ℂ] DerivativeSmoothVectors 𝓘(ℝ, R.lieAlgebra) π.action := by
  let := R.coverChartedSpace p hp
  let := R.lieGroup_cover p hp ∞
  exact (DerivativeSmoothVectors.toSmooth 𝓘(ℝ, R.lieAlgebra) π.action).symm.toLinearMap.comp
    ((π.compactFiniteSmoothPart 𝓘(ℝ, R.lieAlgebra)).subtype.comp A)

/-- In the derivative-topology model the adjoint satisfies the compact and
lifted exponential intertwining conditions at the dual exponent. -/
theorem isCompactFamilyIntertwinerAt_frobeniusAdjointSmooth (hR : R.IsInnerType) :
    letI := R.coverChartedSpace p hp
    letI := R.lieGroup_cover p hp ∞
    IsCompactFamilyIntertwinerAt p P d.inducing.action 𝓘(ℝ, R.lieAlgebra) π.action ξ
      (d.frobeniusAdjointSmooth ν μ hP) := by
  let := R.coverChartedSpace p hp
  let := R.lieGroup_cover p hp ∞
  constructor
  · intro k w
    apply (DerivativeSmoothVectors.toSmooth 𝓘(ℝ, R.lieAlgebra) π.action).injective
    apply Subtype.ext
    change j (A (inducedFamilyKFiniteAction p P d.inducing.action k w)) =
      π.action (k : E) (j (A w))
    rw [d.frobeniusAdjoint_compact]
    rfl
  · intro w
    let e := minimalCoverInducedCompactRestrictionEquiv p P hp d.inducing.action hP ξ
    let F := e.symm w.val
    refine ⟨F, funext (minimalCoverInducedCompactRestrictionEquiv_symm_apply p P hp
      d.inducing.action hP ξ w.val), ?_⟩
    intro X
    refine ⟨L X w, fun k => ?_, ?_⟩
    · rw [minimalCoverInducedCompactLieOperator_apply]
      simpa only [R.coverOneParameter_apply p hp, smul_neg, R.coverExp_neg p hp] using
        hasDerivAt_coverInducedSectionLeftDerivative p P d.inducing.action (hp := hp) (-X) F k
    · change HasDerivAt (fun t : ℝ => π.action (R.coverOneParameter p X (ofAdd t)) (j (A w)))
        (j (A (L X w))) 0
      rw [d.frobeniusAdjoint_lie ν μ hP hR]
      simpa only [R.coverOneParameter_apply p hp, zero_smul, R.coverExp_zero p hp, map_one,
        one_apply_eq_self, R.coverCompactFiniteLieAction_real p hp π] using
        R.hasDerivAt_coverExp_orbit p hp π.action (j (A w)) X 0 (A w).val.property

end Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient
