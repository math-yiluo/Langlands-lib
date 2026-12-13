import Langlands.Representation.Archimedean.CoverJacquetFrobeniusAdjointLie
import Langlands.Representation.Archimedean.CoverRayleighSpectral

/-! # The change of exponent in the compact Frobenius differential -/


set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Function Filter Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Multiplicative Set
open scoped ContDiff Manifold InnerProductSpace TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing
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
local notation "I" => 𝓘(ℝ, R.lieAlgebra)

/-- The factor on the covered group for changing the parameter from η to ζ. -/
def exponentMultiplier (p : E →* G) (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) (η ζ : P.ComplexDual) (g : E) : ℂ :=
  Complex.exp ((η - ζ) (P.coverSplitCoordinate p hp hP g))

omit [MeasurableSpace E] [BorelSpace E] in
private theorem multiplier_left (η ζ : P.ComplexDual) (k : K) (g : E) :
    exponentMultiplier p hp hP η ζ (k * g) = exponentMultiplier p hp hP η ζ g := by
  obtain ⟨a, Y, n, rfl⟩ := P.exists_coverKAN p hp hP g
  unfold exponentMultiplier
  rw [← mul_assoc, ← mul_assoc, ← Subgroup.coe_mul,
    P.coverSplitCoordinate_coverKAN, P.coverSplitCoordinate_coverKAN]

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
omit [MeasurableSpace E] [BorelSpace E] in
private theorem exists_multiplier_derivative (η ζ : P.ComplexDual) (X : R.lieAlgebra) :
    ∃ b : C(↥K, ℂ), ∀ k : K, HasDerivAt
      (fun t : ℝ => exponentMultiplier p hp hP η ζ ((R.coverExp p (t • X))⁻¹ * k))
      (b k) 0 := by
  let := R.expChartedSpace
  let := R.coverChartedSpace p hp
  let := R.lieGroup_cover p hp ∞
  obtain ⟨B, hB, he⟩ := P.exists_coverSplitCoordinate_base p hp hP
  let ℓ : P.splitPart →L[ℝ] ℂ := (η - ζ).toContinuousLinearMap
  let F (g : E) := exponentMultiplier p hp hP η ζ g⁻¹
  have hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F := by
    unfold F exponentMultiplier
    rw [he]
    exact Complex.contDiff_exp.contMDiff.comp
      (ℓ.contDiff.contMDiff.comp ((hB.comp (R.contMDiff_coverProjection p hp)).comp
        (contMDiff_inv I ∞)))
  let L : R.lieAlgebra →L[ℝ] ℂ := mfderiv I 𝓘(ℝ, ℂ) F (1 : E)
  refine ⟨⟨fun k => L (R.adjoint (p (k : E)⁻¹) X), L.continuous.comp
    ((continuous_coverAdjoint R p hp X).comp continuous_subtype_val.inv)⟩, fun k => ?_⟩
  let Y := R.adjoint (p (k : E)⁻¹) X
  have hd : HasMFDerivAt I 𝓘(ℝ, ℂ) F (R.coverExp p ((0 : ℝ) • Y)) L := by
    rw [zero_smul, R.coverExp_zero p hp]
    exact (hF.mdifferentiableAt (by simp)).hasMFDerivAt
  have h := hd.comp 0 (R.hasMFDerivAt_coverExp_smul p hp Y)
  rw [hasMFDerivAt_iff_hasFDerivAt] at h
  have h' : HasDerivAt (fun t : ℝ => F (R.coverExp p (t • Y))) (L ((1 : ℝ) • Y)) 0 :=
    (hasFDerivAt_iff_hasDerivAt (𝕜 := ℝ) (F := ℂ)).mp h
  rw [one_smul] at h'
  refine h'.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  have heq : (R.coverExp p (t • X))⁻¹ * (k : E) = (k : E) * (R.coverExp p (t • Y))⁻¹ := by
    have hc := R.coverExp_adjoint p hp (k : E)⁻¹ (t • X)
    rw [map_smul] at hc
    change R.coverExp p (t • Y) = (k : E)⁻¹ * R.coverExp p (t • X) * (k : E)⁻¹⁻¹ at hc
    rw [hc]
    group
  dsimp only
  rw [heq, multiplier_left]

local notation "V" => (R.coverCompactFinitePart p hp π : Type _)
local notation "D" => R.coverCompactFiniteLieAction p hp π
local notation "B" => d.frobeniusCompactFinite ν μ hP
local notation "ξ" => P.hermitianDualExponent d.normalizedExponent
local notation "L" => minimalCoverInducedCompactLieOperator p P hp d.inducing.action hP ξ

private theorem section_change (η ζ : P.ComplexDual) (v : V) (g : E) :
    (d.frobeniusSectionAt ν μ hP ζ v).val g = exponentMultiplier p hp hP η ζ g •
      (d.frobeniusSectionAt ν μ hP η v).val g := by
  rw [d.frobeniusSectionAt_apply, d.frobeniusSectionAt_apply, smul_smul,
    exponentMultiplier, ← Complex.exp_add, show ∀ a : P.splitPart, (η - ζ) a = η a - ζ a from fun _ => rfl]
  congr 2
  ring

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
private theorem hasDerivAt_dualSection (X : R.lieAlgebra) (v : V) (k : K) :
    HasDerivAt (fun t : ℝ => (d.frobeniusSectionAt ν μ hP ξ v).val
      ((R.coverExp p (t • X))⁻¹ * k)) ((L X (B v)).val k) 0 := by
  let e := minimalCoverInducedCompactRestrictionEquiv p P hp d.inducing.action hP ξ
  have he : e.symm (B v).val = d.frobeniusSectionAt ν μ hP ξ v := by
    apply P.inducedCompactRestriction_injective_of_minimal p hp hP d.inducing.action ξ
    funext a
    change (e.symm (B v).val).val a = (d.frobeniusSectionAt ν μ hP ξ v).val a
    rw [d.frobeniusSectionAt_compact, ← d.frobeniusCompactFinite_apply ν μ hP]
    exact minimalCoverInducedCompactRestrictionEquiv_symm_apply p P hp d.inducing.action hP ξ
      (B v).val a
  rw [minimalCoverInducedCompactLieOperator_apply, ← he]
  simpa only [R.coverOneParameter_apply p hp, smul_neg, R.coverExp_neg p hp] using
    hasDerivAt_coverInducedSectionLeftDerivative p P d.inducing.action (hp := hp) (-X)
      (e.symm (B v).val) k

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- The differential at the Hermitian dual exponent differs from the Frobenius
image of the Lie action by multiplication by a continuous scalar on the compact group. -/
theorem exists_frobeniusLieDefect (X : R.lieAlgebra) :
    ∃ b : C(↥K, ℂ), ∀ (v : V) (k : K),
      (L X (B v)).val k = (B (D (1 ⊗ₜ[ℝ] X) v)).val k + b k • (B v).val k := by
  obtain ⟨b, hb⟩ := exists_multiplier_derivative (p := p) (hp := hp) hP d.normalizedExponent ξ X
  refine ⟨b, fun v k => ?_⟩
  have hd := (hb k).smul (d.hasDerivAt_frobeniusSection ν μ hP v X k)
  have hm : exponentMultiplier p hp hP d.normalizedExponent ξ k = 1 := by
    rw [exponentMultiplier, P.coverSplitCoordinate_compact, map_zero, Complex.exp_zero]
  simp only [zero_smul, R.coverExp_zero p hp, inv_one, one_mul, hm, one_smul,
    d.frobeniusSectionAt_compact] at hd
  rw [d.frobeniusCompactFinite_apply, d.frobeniusCompactFinite_apply]
  apply (d.hasDerivAt_dualSection ν μ hP X v k).unique
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  exact d.section_change ν μ hP d.normalizedExponent ξ v _

local notation "j" => R.coverCompactFiniteInclusion p hp π
local notation "A" => d.frobeniusAdjoint ν μ hP
local notation "T" => d.rayleighNormal ν μ hP
local notation "U" => R.coverRayleighOp p hp π

private theorem imaginary_sub {Z : Type*} [AddCommGroup Z] [Module ℂ Z] (x y : Z) :
    Complex.I • x - Complex.I • y = (-Complex.I) • (y - x) := by
  rw [neg_smul, smul_sub, neg_sub]

set_option backward.isDefEq.respectTransparency false in
private theorem normal_commutator (hR : R.IsInnerType) (X : R.lieAlgebra) (u : V) :
    T (U X u) - U X (T u) =
      (-Complex.I) • A (L X (B u) - B (D (1 ⊗ₜ[ℝ] X) u)) := by
  rw [map_sub, d.frobeniusAdjoint_lie ν μ hP hR]
  change T (Complex.I • D (1 ⊗ₜ[ℝ] X) u) - Complex.I • D (1 ⊗ₜ[ℝ] X) (T u) = _
  rw [map_smul]
  exact imaginary_sub (T (D (1 ⊗ₜ[ℝ] X) u)) (D (1 ⊗ₜ[ℝ] X) (T u))

variable [CompactSpace (R.coverMaximalCompact p)] [SecondCountableTopology (R.coverMaximalCompact p)]
local notation "J" => d.rayleighTest ν μ
local notation "c" => d.frobeniusCompactTest ν μ
local notation "ι" => ContinuousMap.toLp (E := d.inducing.Space) 2 ν ℂ

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
include hP in
private theorem exists_rayleighDefect_bound (hR : R.IsInnerType) (X : R.lieAlgebra) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u v : V,
      ‖⟪J (U X u), J v⟫_ℂ - ⟪J u, J (U X v)⟫_ℂ‖ ≤ M * ‖J u‖ * ‖J v‖ := by
  obtain ⟨b, hb⟩ := d.exists_frobeniusLieDefect ν μ hP X
  refine ⟨‖b‖, norm_nonneg _, fun u v => ?_⟩
  let w := L X (B u) - B (D (1 ⊗ₜ[ℝ] X) u)
  let f : C(↥K, d.inducing.Space) := ⟨fun k => b k • c u k, b.continuous.smul (c u).continuous⟩
  have he (k : K) : w.val k = f k := by
    change (L X (B u)).val k - (B (D (1 ⊗ₜ[ℝ] X) u)).val k = b k • c u k
    rw [hb, add_sub_cancel_left, d.frobeniusCompactFinite_apply, d.frobeniusCompactTest_apply]
  have hi : ⟪j (A w), j v⟫_ℂ = ⟪ι f, J v⟫_ℂ := by
    change _ = ⟪ι f, ι (c v)⟫_ℂ
    rw [d.inner_frobeniusAdjoint, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν f,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν (c v)] with k hf hv
    rw [hf, hv, he, d.frobeniusCompactFinite_apply, d.frobeniusCompactTest_apply]
  have hn : ‖ι f‖ ≤ ‖b‖ * ‖J u‖ := by
    change ‖ι f‖ ≤ ‖b‖ * ‖ι (c u)‖
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν f,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν (c u)] with k hf hu
    rw [hf, hu, show f k = b k • c u k from rfl, norm_smul]
    exact mul_le_mul_of_nonneg_right (b.norm_coe_le_norm k) (norm_nonneg _)
  rw [← d.inner_rayleighNormal ν μ hP, ← d.inner_rayleighNormal ν μ hP,
    ← R.inner_coverRayleighOp, ← inner_sub_left, ← map_sub,
    d.normal_commutator ν μ hP hR, map_smul, inner_smul_left, norm_mul,
    RCLike.norm_conj, norm_neg, Complex.norm_I, one_mul, hi]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

private local instance : InnerProductSpace ℝ π.Space := InnerProductSpace.rclikeToReal ℂ _

include hP in
/-- The compact Frobenius test satisfies the uniform pairing error estimate
for the symmetric operators attached to a finite Lie algebra basis. -/
theorem almostSymmetric_rayleighTest (hR : R.IsInnerType) {n : ℕ}
    (Y : Module.Basis (Fin n) ℝ R.lieAlgebra) :
    letI := InnerProductSpace.rclikeToReal ℂ (Lp d.inducing.Space 2 ν)
    ∃ M : ℝ, 0 ≤ M ∧ (R.coverRayleighSystem p hp π Y).AlmostSymmetric ()
      ((J).restrictScalars ℝ) M := by
  let := InnerProductSpace.rclikeToReal ℂ (Lp d.inducing.Space 2 ν)
  choose M hM h using fun i => d.exists_rayleighDefect_bound ν μ hP hR (Y i)
  refine ⟨∑ i, M i, Finset.sum_nonneg fun i _ => hM i, fun i u v => ?_⟩
  change |⟪J (U (Y i) u), J v⟫_ℝ - ⟪J u, J (U (Y i) v)⟫_ℝ| ≤ _
  rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ, ← map_sub]
  have hm : M i ≤ ∑ a, M a := Finset.single_le_sum (f := M) (fun a _ => hM a) (Finset.mem_univ i)
  exact (Complex.abs_re_le_norm _).trans ((h i u v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (norm_nonneg _)) (norm_nonneg _)))

end Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient
