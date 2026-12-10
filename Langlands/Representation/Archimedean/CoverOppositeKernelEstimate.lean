import Langlands.Representation.Archimedean.CompactCovariantKernelTest
import Langlands.Representation.Archimedean.CoverOppositeUniformCoefficient

/-!
# Uniform contraction of the lifted compact kernel

A localized split translate defines a compact kernel. Its normalized operator
approaches the scalar identity with a first compact derivative bound.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Set Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

local notation "K" => R.coverMaximalCompact p
local notation "M" => Subgroup.comap (Subgroup.subtype (R.coverMaximalCompact p)) (P.coverM p)
local notation "W" => P.oppositePair.nilradicalLieSpace
local notation "c" => fun Y : W =>
  P.coverCompactCoordinate p hp hP (R.coverExp p (Y : R.lieAlgebra))
local notation "γ" => R.compactOneParameter p
local notation "a" => fun s : ℝ => P.coverA p (s • P.regularElement)

omit [CompleteSpace V] in
private theorem isSmoothAlong_compact_mul_left (u : K → V) (hu : IsSmoothAlong γ u) (k : K) :
    IsSmoothAlong γ (fun l : K => u (k * l)) := by
  obtain ⟨D, hD₀, hc, hd⟩ := hu
  refine ⟨fun q l => D q (k * l), by simp only [hD₀],
    fun q => (hc q).comp (continuous_const.mul continuous_id), fun X q l => ?_⟩
  simpa only [mul_assoc] using hd X q (k * l)

omit [CompleteSpace V] in
private theorem norm_coverCompactRightDerivative_mul_left_le [CompactSpace K]
    (u : K → V) (hu : IsSmoothAlong γ u) (k : K) (X : R.realKAlgebra) :
    ‖R.coverCompactRightDerivative p (fun l : K => u (k * l))
      (isSmoothAlong_compact_mul_left p u hu k) X‖ ≤
      ‖R.coverCompactRightDerivative p u hu X‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro l
  simpa only [RealReductiveGroup.coverCompactRightDerivative, ContinuousMap.coe_mk,
    rightDerivative, mul_assoc] using (R.coverCompactRightDerivative p u hu X).norm_coe_le_norm (k * l)

omit [CompleteSpace V] in
private theorem exists_norm_coverCompactSection_mul_inv_opposite_sub_le :
    letI : CompactSpace K :=
      isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
    ∃ (d : ℕ) (X : Fin d → R.realKAlgebra) (ρ : ℝ), 0 < ρ ∧ ∃ D ≥ (0 : ℝ),
      ∀ (u : K → V) (hu : IsSmoothAlong γ u) (k : K) (Y : W), ‖Y‖ ≤ ρ →
        ‖u (k * (c Y)⁻¹) - u k‖ ≤
          (D * ∑ j, ‖R.coverCompactRightDerivative p u hu (X j)‖) * ‖Y‖ := by
  let : CompactSpace K :=
    isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
  obtain ⟨d, X, ρ, hρ, D, hD, htest⟩ :=
    P.exists_norm_coverCompactSection_opposite_sub_le p hp hP (V := V)
  refine ⟨d, X, ρ, hρ, D, hD, fun u hu k Y hY => ?_⟩
  let l := k * (c Y)⁻¹
  have h := htest (fun j => u (l * j)) (isSmoothAlong_compact_mul_left p u hu l) Y hY
  have hnorm := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
    norm_coverCompactRightDerivative_mul_left_le p u hu l (X j))
  have he := h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm hD) (norm_nonneg _))
  rw [norm_sub_rev]
  simpa only [l, mul_assoc, inv_mul_cancel, mul_one] using he

variable {σ : P.coverM p →* (V →L[ℂ] V)} {ν : P.ComplexDual}

omit [CompleteSpace V] in
private theorem continuous_coverSplitSection (F : P.inducedSmooth p σ ν) (s : ℝ) :
    Continuous (fun k : K => F.val ((a s)⁻¹ * (k : E))) := by
  obtain ⟨D, hD, hc, _⟩ := F.property.1
  rw [← hD]
  exact (hc []).comp (continuous_const.mul continuous_subtype_val)

variable [LocallyCompactSpace (P.coverContractingParabolic p)]
  [MeasurableSpace P.oppositePair.nilradicalLieSpace] [BorelSpace P.oppositePair.nilradicalLieSpace]
  [MeasurableSpace (P.CoverCompactQuotient p)] [BorelSpace (P.CoverCompactQuotient p)]
  [MeasurableSpace E] [BorelSpace E]
  (μ : Measure (R.coverMaximalCompact p))

local notation "mass" => P.coverOppositePowerMass p hp hP μ

/-- The scalar obtained by compact Schur averaging the exact vector mass
against the value of the seed at the identity. -/
def coverOppositeKernelScalar (ν : P.ComplexDual) (seed : C(K, V)) (N : ℕ) : ℂ :=
  inner ℂ (seed 1) (P.coverOppositeVectorMass p hp hP μ ν seed N) / (Module.finrank ℂ V : ℂ)

variable [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
  [IsHaarMeasure μ] [Measure.IsMulRightInvariant μ]

local notation "α" => fun (ν : P.ComplexDual) (N : ℕ) (s : ℝ) =>
  ((mass N : ℝ) : ℂ)⁻¹ * (P.coverSplitMatrixCoefficientScale p hp ν s)⁻¹

/-- The compact kernel of the split translate, divided by its modular split
scalar and determinant-power mass. -/
def coverNormalizedSplitKernel (F : P.inducedSmooth p σ ν) (w : V) (N : ℕ) (s : ℝ)
    (u : C(K, V)) : C(K, V) :=
  ⟨fun x => α ν N s • ∫ k : K, inner ℂ w (u (x * k⁻¹)) • F.val ((a s)⁻¹ * (k : E)) ∂μ, by
    let : CompactSpace K :=
      isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
    let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set E)
    have hc : Continuous (fun z : K × K => inner ℂ w (u (z.1 * z.2⁻¹)) •
        F.val ((a s)⁻¹ * (z.2 : E))) :=
      (continuous_const.inner (u.continuous.comp (continuous_fst.mul continuous_snd.inv))).smul
        ((P.continuous_coverSplitSection p F s).comp continuous_snd)
    apply continuous_const.smul
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := μ) hc isCompact_univ⟩

variable [MeasurableSpace ((P.coverM p).comap (R.coverMaximalCompact p).subtype)]
  [BorelSpace ((P.coverM p).comap (R.coverMaximalCompact p).subtype)]
  (η : Measure ((P.coverM p).comap (R.coverMaximalCompact p).subtype))
  [IsProbabilityMeasure η] [Measure.IsMulLeftInvariant η] [Measure.IsMulRightInvariant η]
  [FiniteDimensional ℂ V]
  (hσc : IsContinuousRepresentation σ) (hσ : ∀ (m : P.coverM p) (w : V), ‖σ m w‖ = ‖w‖)
  (hirr : IsTopologicallyIrreducible σ)

local notation "iM" => Subgroup.subtype M
local notation "ιM" => Subgroup.inclusion (P.coverM_le_coverMaximalCompact_of_minimal p hP)
local notation "jM" => MonoidHom.codRestrict
  (MonoidHom.comp (Subgroup.subtype (R.coverMaximalCompact p)) (Subgroup.subtype M))
  (P.coverM p) Subtype.property

include η hσc hσ hirr in
/-- Choose a localization power at least `Nmin` for which the identity scalar
is bounded away from zero on a compact parameter set. The normalized kernel
differs from that scalar operator by an exponentially decaying first compact
derivative bound. -/
theorem exists_coverNormalizedSplitKernel_sub_le_with_lower_bound
    (hr : P.IsAmbientRegular) {Q : Set P.ComplexDual} (hQ : IsCompact Q)
    (seed : C(K, V)) (hseed : seed 1 ≠ 0) (Nmin : ℕ) :
    letI : CompactSpace K :=
      isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
    ∃ N : ℕ, Nmin ≤ N ∧ N ≠ 0 ∧ 0 < mass N ∧
      ∃ (d : ℕ) (X : Fin d → R.realKAlgebra), ∃ D ≥ (0 : ℝ), ∃ A ≥ (0 : ℝ),
        ∃ δ > (0 : ℝ), ∃ β > (0 : ℝ), ∀ ν ∈ Q,
          β ≤ ‖P.coverOppositeKernelScalar p hp hP μ ν seed N‖ ∧
          ∀ (s : ℝ), 0 ≤ s → ∀ (F : P.inducedSmooth p σ ν) (u : C(K, V))
            (hu : IsSmoothAlong γ u),
            (∀ k : K, F.val (k : E) = coverLocalizedCompactSection p P hp seed N k) →
            (∀ (k : K) (m : P.coverM p), u (k * ιM m) = σ m⁻¹ (u k)) →
            ‖P.coverNormalizedSplitKernel p hp hP μ F (seed 1) N s u -
              P.coverOppositeKernelScalar p hp hP μ ν seed N • u‖ ≤
              A * Real.exp (-s * δ) * (‖u‖ + D * ∑ j, ‖R.coverCompactRightDerivative p u hu (X j)‖) := by
  let : CompactSpace K :=
    isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set E)
  let : CompactSpace M := isCompact_iff_compactSpace.mp
    (((P.isCompact_coverM_of_minimal p hp hP).isClosed.preimage continuous_subtype_val).isCompact)
  let : SecondCountableTopology M := TopologicalSpace.Subtype.secondCountableTopology (M : Set K)
  let : Nontrivial V := hirr.1
  have hdim : 0 < (Module.finrank ℂ V : ℝ) := by exact_mod_cast Module.finrank_pos
  let w := seed 1
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr hseed
  obtain ⟨d, X, ρ, hρ, D, hD, hDiff⟩ :=
    P.exists_norm_coverCompactSection_mul_inv_opposite_sub_le p hp hP (V := V)
  obtain ⟨N, hmin, hN, hMass, A, hA, δ, hδ, hEstimate⟩ :=
    P.exists_coverNormalizedSplitMatrixCoefficient_sub_vectorMass_le_with_lower_bound
      p hp hP μ η hσ hr hQ seed ρ hρ (‖w‖ / 2) (by positivity) Nmin
  refine ⟨N, hmin, hN, hMass, d, X, D, hD, A * ‖w‖, by positivity, δ, hδ,
    ‖w‖ ^ 2 / (2 * (Module.finrank ℂ V : ℝ)), by positivity, fun ν hν => ⟨?_, ?_⟩⟩
  · let z := P.coverOppositeVectorMass p hp hP μ ν seed N
    have hsmall : ‖inner ℂ w (z - w)‖ ≤ ‖w‖ * (‖w‖ / 2) :=
      (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hEstimate ν hν).1.le hw.le)
    have hself : ‖inner ℂ w w‖ = ‖w‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K, norm_pow]; simp
    have htri := norm_sub_le_norm_sub_add_norm_sub (inner ℂ w w) (inner ℂ w z) 0
    rw [sub_zero, sub_zero, norm_sub_rev (inner ℂ w w) (inner ℂ w z), ← inner_sub_right, hself] at htri
    change ‖w‖ ^ 2 / (2 * (Module.finrank ℂ V : ℝ)) ≤ ‖inner ℂ w z / (Module.finrank ℂ V : ℂ)‖
    rw [norm_div, Complex.norm_natCast, ← div_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hdim.le
  intro s hs F u hu hF hCov
  let q : C(K, V) := ⟨fun k => F.val ((a s)⁻¹ * (k : E)), P.continuous_coverSplitSection p F s⟩
  let τ := σ.comp jM
  have hτc : IsContinuousRepresentation τ := hσc.comp
    (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).prodMap continuous_id)
  have hτ (m : M) (y : V) : ‖τ m y‖ = ‖y‖ := hσ (jM m) y
  have hτirr : IsTopologicallyIrreducible τ := by
    refine ⟨hirr.1, fun U hU hstab => hirr.2 U hU fun m y hy => ?_⟩
    exact hstab ⟨ιM m, m.property⟩ y hy
  have huCov (k : K) (m : M) : u (k * iM m) = τ m⁻¹ (u k) := hCov k (jM m)
  have hqCov (k : K) (m : M) : q (k * iM m) = τ m⁻¹ (q k) := by
    have h := F.property.2 ((a s)⁻¹ * (k : E)) (jM m) 0 1
    have hm : ((jM m : P.coverM p) : E) = ((iM m : K) : E) := rfl
    simpa only [q, τ, ContinuousMap.coe_mk, MonoidHom.comp_apply, map_inv, Subgroup.coe_mul,
      P.coverA_zero p hp, Subgroup.coe_one, mul_one, map_zero, Complex.ofReal_zero, add_zero,
      neg_zero, Complex.exp_zero, one_smul, mul_assoc, hm] using h
  let D₀ := D * ∑ j, ‖R.coverCompactRightDerivative p u hu (X j)‖
  have hD₀ : 0 ≤ D₀ := mul_nonneg hD (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  let B := A * ‖w‖ * Real.exp (-s * δ) * (‖u‖ + D₀)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  apply (ContinuousMap.norm_le _ hB).2
  intro x
  let z := P.coverOppositeVectorMass p hp hP μ ν seed N
  let b := P.coverOppositeKernelScalar p hp hP μ ν seed N
  let T := P.coverNormalizedSplitKernel p hp hP μ F w N s u
  have hPair (y : V) : ‖inner ℂ y (T x - b • u x)‖ ≤ B * ‖y‖ := by
    let v₀ := compactSectionKernelTest u x w y
    let v := compactCovariantAverage iM continuous_subtype_val τ hτc η v₀
    have hvCov (k : K) (m : P.coverM p) : v (k * ιM m) = σ m⁻¹ (v k) :=
      compactCovariantAverage_mul iM continuous_subtype_val τ hτc η v₀ k ⟨ιM m, m.property⟩
    have hvDiff (Y : W) (hY : ‖Y‖ ≤ ρ) : ‖v (c Y) - v 1‖ ≤ (D₀ * ‖w‖ * ‖y‖) * ‖Y‖ := by
      have h := norm_sub_compactCovariantKernelTest_le iM continuous_subtype_val τ hτc η hτ
        u x (c Y) w y (D₀ * ‖Y‖) (fun k => hDiff u hu k Y hY)
      exact h.trans_eq (by ring)
    have hvNorm : ‖v‖ ≤ ‖u‖ * ‖w‖ * ‖y‖ := by
      apply (norm_compactCovariantAverage_le iM continuous_subtype_val τ hτc η hτ v₀).trans
      apply (ContinuousMap.norm_le _ (by positivity)).2
      intro k
      rw [compactSectionKernelTest_apply, norm_smul]
      exact mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (u.norm_coe_le_norm _) hw.le)) (norm_nonneg _)
    have hTest := (hEstimate ν hν).2 s hs F v (D₀ * ‖w‖ * ‖y‖) (by positivity) hF hvCov hvDiff
    have hlead : inner ℂ (v 1) z = inner ℂ y (b • u x) := by
      rw [inner_smul_right]
      exact inner_compactCovariantKernelTest_one_eq iM continuous_subtype_val τ hτc η hτ
        hτirr u huCov x w y z
    have hcoef : P.coverNormalizedSplitMatrixCoefficient p hp hP μ F v N s = inner ℂ y (T x) := by
      have hint : Integrable (fun k : K => inner ℂ w (u (x * k⁻¹)) • q k) μ :=
        ((continuous_const.inner (u.continuous.comp (continuous_const.mul continuous_inv))).smul
          q.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      change (((mass N : ℝ) : ℂ)⁻¹ * ((P.coverSplitMatrixCoefficientScale p hp ν s)⁻¹ *
        ∫ k, inner ℂ (v k) (q k) ∂μ)) =
        inner ℂ y (α ν N s • ∫ k, inner ℂ w (u (x * k⁻¹)) • q k ∂μ)
      rw [inner_smul_right, ← integral_inner hint, ← mul_assoc]
      apply congrArg (fun z : ℂ => α ν N s * z)
      rw [integral_inner_compactCovariantAverage iM continuous_subtype_val τ hτc η hτ μ
        v₀ q hqCov]
      apply integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      simp only [v₀, compactSectionKernelTest_apply, inner_smul_left, inner_smul_right, inner_conj_symm]
    rw [hcoef, hlead, ← inner_sub_right] at hTest
    calc
      _ ≤ A * Real.exp (-s * δ) * (‖v‖ + D₀ * ‖w‖ * ‖y‖) := hTest
      _ ≤ A * Real.exp (-s * δ) * (‖u‖ * ‖w‖ * ‖y‖ + D₀ * ‖w‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hvNorm le_rfl) (by positivity)
      _ = _ := by dsimp [B]; ring
  let e := T x - b • u x
  change ‖e‖ ≤ B
  by_cases he : e = 0
  · simpa only [he, norm_zero] using hB
  have hb : ‖e‖ * ‖e‖ ≤ B * ‖e‖ := by
    simpa [e, inner_self_eq_norm_sq_to_K, norm_pow, pow_two] using hPair e
  exact le_of_mul_le_mul_right hb (norm_pos_iff.mpr he)

include η hσc hσ hirr in
/-- Uniform scalar lower bound and compact first-derivative error for the split kernel. -/
theorem exists_coverNormalizedSplitKernel_sub_le
    (hr : P.IsAmbientRegular) {Q : Set P.ComplexDual} (hQ : IsCompact Q)
    (seed : C(K, V)) (hseed : seed 1 ≠ 0) :
    letI : CompactSpace K :=
      isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
    ∃ N : ℕ, N ≠ 0 ∧ 0 < mass N ∧
      ∃ (d : ℕ) (X : Fin d → R.realKAlgebra), ∃ D ≥ (0 : ℝ), ∃ A ≥ (0 : ℝ),
        ∃ δ > (0 : ℝ), ∃ β > (0 : ℝ), ∀ ν ∈ Q,
          β ≤ ‖P.coverOppositeKernelScalar p hp hP μ ν seed N‖ ∧
          ∀ (s : ℝ), 0 ≤ s → ∀ (F : P.inducedSmooth p σ ν) (u : C(K, V))
            (hu : IsSmoothAlong γ u),
            (∀ k : K, F.val (k : E) = coverLocalizedCompactSection p P hp seed N k) →
            (∀ (k : K) (m : P.coverM p), u (k * ιM m) = σ m⁻¹ (u k)) →
            ‖P.coverNormalizedSplitKernel p hp hP μ F (seed 1) N s u -
              P.coverOppositeKernelScalar p hp hP μ ν seed N • u‖ ≤
              A * Real.exp (-s * δ) * (‖u‖ + D * ∑ j, ‖R.coverCompactRightDerivative p u hu (X j)‖) := by
  let : CompactSpace K :=
    isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
  obtain ⟨N, _, hN⟩ :=
    P.exists_coverNormalizedSplitKernel_sub_le_with_lower_bound
      p hp hP μ η hσc hσ hirr hr hQ seed hseed 0
  exact ⟨N, hN⟩

end Langlands.RealReductive.ParabolicPair
