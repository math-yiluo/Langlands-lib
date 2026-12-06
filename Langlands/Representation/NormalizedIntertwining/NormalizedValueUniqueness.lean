import Langlands.Representation.GodementJacquet.FunctionalEquationProducts
import Langlands.Representation.NormalizedIntertwining.Normalized
import Langlands.Representation.NormalizedIntertwining.PresentationUniqueness
import Langlands.Representation.NormalizedIntertwining.CocycleRegular

/-!
# Uniqueness of regular values of the normalized operator

Uniqueness of the pair factors and agreement of the unnormalized integrals
determine the regular values of every normalized presentation.
-/

noncomputable section

open Filter MeasureTheory Polynomial
open scoped Topology

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}

private theorem exists_inversionChamber_normalizingNumerator_ne_zero
    (T : F.TopologicalData) {m : ℕ} (σ : Equiv.Perm (Fin m)) (c : ℝ)
    (L : Fin m → Fin m → ℂ[X])
    (hL : ∀ ij ∈ permutationInversions m σ, L ij.1 ij.2 ≠ 0) :
    ∃ s : Fin m → ℂ, (∀ ij ∈ permutationInversions m σ, c < (s ij.1 - s ij.2).re) ∧
      normalizingNumerator T σ L s ≠ 0 := by
  let s (r : ℝ) (i : Fin m) : ℂ := ((-(r * i.val) : ℝ) : ℂ)
  have hray (ij : Fin m × Fin m) (hij : ij ∈ permutationInversions m σ) :
      ∀ᶠ r in atTop, c < (s r ij.1 - s r ij.2).re ∧
        (L ij.1 ij.2).eval (spectralPoint T.residueCardinality
          (1 + s r ij.1 - s r ij.2)) ≠ 0 := by
    have hij' : ij.1.val + 1 ≤ ij.2.val :=
      ((mem_permutationInversions_iff m σ ij).mp hij).1
    have hgap : (ij.1.val : ℝ) + 1 ≤ ij.2.val := by exact_mod_cast hij'
    let ε : ℝ := ij.2.val - ij.1.val
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hfinite := GodementJacquet.finite_ray_zeros T.residueCardinality_gt_one 1 ε hε.ne'
      (hL ij hij)
    obtain ⟨b, hb⟩ := hfinite.bddAbove
    filter_upwards [eventually_gt_atTop (max c 0), eventually_gt_atTop b] with r hr hbr
    have hcr := (le_max_left c 0).trans_lt hr
    have h0r := (le_max_right c 0).trans_lt hr
    constructor
    · have hmul := mul_le_mul_of_nonneg_left hgap h0r.le
      simp only [s, Complex.sub_re, Complex.ofReal_re]
      linarith
    · intro he
      apply hbr.not_ge
      apply hb
      change (L ij.1 ij.2).eval (spectralPoint T.residueCardinality (1 + (↑(ε * r) : ℂ))) = 0
      convert he using 3
      push_cast [s, ε]
      ring
  obtain ⟨r, hr⟩ := ((Finset.eventually_all (permutationInversions m σ)).2 hray).exists
  exact ⟨s r, fun ij hij => (hr ij hij).1, Finset.prod_ne_zero_iff.mpr fun ij hij => (hr ij hij).2⟩

private theorem continuous_normalizingNumerator (T : F.TopologicalData) {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (L : Fin m → Fin m → ℂ[X]) :
    Continuous (normalizingNumerator T σ L) := by
  unfold normalizingNumerator
  apply continuous_finsetProd
  intro ij _
  exact (L ij.1 ij.2).continuous.comp
    ((GodementJacquet.continuous_spectralPoint (zero_lt_one.trans T.residueCardinality_gt_one)).comp
      ((continuous_const.add (continuous_apply ij.1)).sub (continuous_apply ij.2)))

set_option maxHeartbeats 1500000 in
/-- Two normalized presentations have the same cleared numerators at every parameter. -/
theorem normalizedPresentation_cross_eq {N : ℕ} {B : BlockShape N}
    {σ : Equiv.Perm (Fin B.length)}
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {P Q : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hP : IsNormalizedPresentation.{uF, uV} F ψ ν σ π P)
    (hQ : IsNormalizedPresentation.{uF, uV} F ψ ν σ π Q) :
    ∀ t, Q.denAt t • P.num t = P.denAt t • Q.num t := by
  let T := F.canonicalTopologicalData
  let := T.topology
  let := borel F.Carrier
  obtain ⟨L, e, U, hf, hU, hP⟩ := hP
  obtain ⟨L', e', V, hf', hV, hQ⟩ := hQ
  have hl (ij) (hij : ij ∈ permutationInversions B.length σ) :
      L ij.1 ij.2 = L' ij.1 ij.2 := (hf ij hij).1.unique (hf' ij hij).1
  have he (ij) (hij : ij ∈ permutationInversions B.length σ) :
      e ij.1 ij.2 = e' ij.1 ij.2 := (hf ij hij).2.unique (hf' ij hij).2
  have hN (s) : normalizingNumerator T σ L' s = normalizingNumerator T σ L s := by
    exact Finset.prod_congr rfl fun ij hij => by rw [hl ij hij]
  have hD (s) : normalizingDenominator T σ L' e' s = normalizingDenominator T σ L e s := by
    exact Finset.prod_congr rfl fun ij hij => by rw [hl ij hij, he ij hij]
  obtain ⟨c, hc⟩ := hU
  obtain ⟨d, hd⟩ := hV
  obtain ⟨t₀, ht₀, hN₀⟩ := exists_inversionChamber_normalizingNumerator_ne_zero
    T σ (max c d) L fun ij hij => (hf ij hij).1.ne_zero
  refine P.cross_eq_of_eventually_cross_eq Q (t₀ := t₀) ?_
  filter_upwards [(isOpen_inversionChamber σ (max c d)).mem_nhds ht₀,
    ((continuous_normalizingNumerator T σ L).continuousAt.eventually_ne hN₀)] with t ht htN
  obtain ⟨hu, hi⟩ := hc t fun ij hij => (le_max_left c d).trans_lt (ht ij hij)
  obtain ⟨hv, hj⟩ := hd t fun ij hij => (le_max_right c d).trans_lt (ht ij hij)
  have huv := IsIntertwiningIntegral.unique hi hj
  let a := normalizingNumerator T σ L t
  let b := normalizingDenominator T σ L e t
  have clear (R S : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
      (hs : S.IsRegularAt t) (h : (a * S.denAt t) • R.num t = (R.denAt t * b) • S.num t) :
      a • R.num t = (R.denAt t * b) • S.value t := by
    change S.denAt t ≠ 0 at hs
    apply smul_right_injective _ hs
    change S.denAt t • (a • R.num t) = S.denAt t • ((R.denAt t * b) • S.value t)
    rw [smul_smul, mul_comm (S.denAt t) a, h, RationalFamily.value, smul_smul, smul_smul,
      mul_right_comm (S.denAt t) (R.denAt t * b), mul_inv_cancel₀ hs, one_mul]
  have hp := clear P U hu (hP t)
  have hq := clear Q V hv (by
    have h := hQ t
    change (normalizingNumerator T σ L' t * V.denAt t) • Q.num t =
      (Q.denAt t * normalizingDenominator T σ L' e' t) • V.num t at h
    rw [hN t, hD t] at h
    exact h)
  apply smul_right_injective _ htN
  change a • (Q.denAt t • P.num t) = a • (P.denAt t • Q.num t)
  rw [smul_comm a (Q.denAt t), smul_comm a (P.denAt t), hp, hq, huv,
    smul_smul, smul_smul, mul_left_comm (Q.denAt t) (P.denAt t)]

/-- The normalized operator has a unique value at a point of holomorphy. -/
theorem IsNormalizedValue.unique {N : ℕ} {B : BlockShape N}
    {σ : Equiv.Perm (Fin B.length)}
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B} {s : Fin B.length → ℂ}
    {A A' : InducedMap F.canonicalTopologicalData B π s (permutedBlocks σ π)
      (permutedParameter σ s)}
    (h : IsNormalizedValue.{uF, uV} F ψ ν σ π s A)
    (h' : IsNormalizedValue.{uF, uV} F ψ ν σ π s A') : A = A' := by
  obtain ⟨P, hp, hp', rfl⟩ := h
  obtain ⟨Q, hq, hq', rfl⟩ := h'
  exact P.value_eq_of_cross_eq Q (normalizedPresentation_cross_eq hp hq s) hp' hq'

end Langlands.NormalizedIntertwining
