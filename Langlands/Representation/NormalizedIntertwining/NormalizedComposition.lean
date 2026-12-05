import Langlands.Representation.NormalizedIntertwining.PresentationCalculus
import Langlands.Representation.NormalizedIntertwining.Cocycle
import Langlands.Representation.NormalizedIntertwining.UnnormalizedExistence
import Langlands.Representation.NormalizedIntertwining.PairFactorExistence
import Langlands.Representation.RankinSelberg.LanglandsLFactor

/-!
# Existence and composition of normalized presentations

From a presentation `P₀` of `M(σ, π, ·)` and the pair factors, the scaled presentation
`r(σ, π, ·)⁻¹ P₀` is a normalized presentation. With the cocycle relation, normalized
presentations regular at `s` and at `σs` compose to a normalized presentation of the product
permutation, regular at `s`, whose value is the composite. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Polynomial

universe uF uV

/-! ### Scalar identities -/

section Scalars

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem smul_relation_of_cocycle {d₃ D a d₀ b : ℂ} {X n₃ n₀ : M} (hc : d₃ • X = D • n₃)
    (hd : d₃ = a * d₀) (hn : n₃ = b • n₀) : (a * d₀) • X = (D * b) • n₀ := by
  rw [← hd, hc, hn, smul_smul]

theorem inv_smul_eq_of_cocycle {d₃ D : ℂ} {X n₃ : M} (hc : d₃ • X = D • n₃) (hd : d₃ ≠ 0)
    (hD : D ≠ 0) : d₃⁻¹ • n₃ = D⁻¹ • X := by
  have h : n₃ = (D⁻¹ * d₃) • X := by
    rw [mul_smul, hc, smul_smul, inv_mul_cancel₀ hD, one_smul]
  rw [h, smul_smul, ← mul_assoc, mul_comm d₃⁻¹, mul_assoc, inv_mul_cancel₀ hd, mul_one]

end Scalars

/-! ### Nonvanishing of the normalizing numerator -/

/-- A polynomial with constant coefficient `1`, evaluated at `q^{-x}` with `q > 1`, does not
vanish on a right half-plane. -/
theorem eval_spectralPoint_ne_zero_of_coeff_zero {q : ℕ} (hq : 1 < q) {P : ℂ[X]}
    (hP : P.coeff 0 = 1) :
    ∃ σ₀ : ℝ, ∀ x : ℂ, σ₀ < x.re → P.eval (RankinSelberg.spectralPoint q x) ≠ 0 := by
  have h0 : P.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hP]
    exact one_ne_zero
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    ((P.continuous.continuousAt (x := 0)).eventually_ne h0)
  have hq0 : 0 < q := lt_trans Nat.zero_lt_one hq
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  refine ⟨-Real.logb q δ, fun s hs => hball ?_⟩
  rw [dist_zero_right, RankinSelberg.spectralPoint, Complex.norm_natCast_cpow_of_pos hq0,
    Complex.neg_re]
  calc (q : ℝ) ^ (-s.re) < (q : ℝ) ^ (Real.logb q δ) :=
        Real.rpow_lt_rpow_of_exponent_lt hqR (by linarith)
    _ = δ := Real.rpow_logb (by positivity) hqR.ne' hδ

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}

/-- An L-polynomial of a pair of blocks has constant coefficient `1`. -/
theorem isBlockPairLPolynomial_coeff_zero {n t : ℕ}
    {π : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {π' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier)} {P : ℂ[X]}
    (h : IsBlockPairLPolynomial.{uF, uV} F ψ ν π π' P) : P.coeff 0 = 1 := by
  cases n with
  | zero => exact False.elim h
  | succ n =>
    cases t with
    | zero => exact False.elim h
    | succ t => exact RankinSelberg.IsLanglandsPairLPolynomial.coeff_zero h

variable {N : ℕ} {B : BlockShape N}

/-- For pair factors `L` and a presentation `P₀` of `M(σ, π, ·)`, the normalizing numerator
and the denominator of `P₀` do not vanish simultaneously everywhere: both are nonzero at
`t_k = M σ(k)` for `M` large. -/
theorem exists_normalizingNumerator_mul_denAt_ne_zero
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B} {σ : Equiv.Perm (Fin B.length)}
    {L : Fin B.length → Fin B.length → ℂ[X]} {e : Fin B.length → Fin B.length → ℂˣ × ℤ}
    {P₀ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hL : IsInversionPairFactors.{uF, uV} F ψ ν σ π L e)
    (hP₀ : IsSelfDualUnnormalizedPresentation F ψ ν σ π P₀) :
    ∃ t, regularEval F.canonicalTopologicalData
        (normalizingNumeratorRegular F.canonicalTopologicalData σ L) t * P₀.denAt t ≠ 0 := by
  obtain ⟨c, hc⟩ := hP₀
  have hq : 1 < F.canonicalTopologicalData.residueCardinality :=
    F.canonicalTopologicalData.residueCardinality_gt_one
  have hev : ∀ᶠ M : ℝ in Filter.atTop, (0 < M ∧ c < M) ∧
      ∀ ij ∈ permutationInversions B.length σ, ∀ x : ℂ, M < x.re →
        (L ij.1 ij.2).eval
          (RankinSelberg.spectralPoint F.canonicalTopologicalData.residueCardinality x) ≠ 0 := by
    refine ((Filter.eventually_gt_atTop 0).and (Filter.eventually_gt_atTop c)).and ?_
    refine (Filter.eventually_all_finset _).2 fun ij hij => ?_
    obtain ⟨σ₀, hσ₀⟩ := eval_spectralPoint_ne_zero_of_coeff_zero hq
      (isBlockPairLPolynomial_coeff_zero (hL ij hij).1)
    filter_upwards [Filter.eventually_ge_atTop σ₀] with M hM x hx
      using hσ₀ x (lt_of_le_of_lt hM hx)
  obtain ⟨M, ⟨hM0, hMc⟩, hML⟩ := hev.exists
  let t : Fin B.length → ℂ := fun k => ((M * ((σ k : ℕ) : ℝ) : ℝ) : ℂ)
  have hre : ∀ ij ∈ permutationInversions B.length σ, M ≤ (t ij.1 - t ij.2).re := by
    intro ij hij
    have hlt : ((σ ij.2 : ℕ) : ℝ) + 1 ≤ ((σ ij.1 : ℕ) : ℝ) := by
      have h := ((mem_permutationInversions_iff B.length σ ij).1 hij).2
      have h' : (σ ij.2 : ℕ) + 1 ≤ (σ ij.1 : ℕ) := h
      exact_mod_cast h'
    simp only [t, Complex.sub_re, Complex.ofReal_re]
    nlinarith
  refine ⟨t, mul_ne_zero ?_ (hc t fun ij hij => lt_of_lt_of_le hMc (hre ij hij)).1⟩
  rw [regularEval_normalizingNumeratorRegular, normalizingNumerator]
  refine Finset.prod_ne_zero_iff.2 fun ij hij => hML ij hij _ ?_
  have h := hre ij hij
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re] at h ⊢
  linarith

/-! ### Normalized presentations from unnormalized ones -/

section Existence

variable {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
  {σ : Equiv.Perm (Fin B.length)}

/-- The presentation `r(σ, π, ·)⁻¹ P₀`: denominator `normalizingNumerator · den₀` and
numerator `normalizingDenominator · num₀`. -/
def normalizedScale (L : Fin B.length → Fin B.length → ℂ[X])
    (e : Fin B.length → Fin B.length → ℂˣ × ℤ)
    (P₀ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (hb : ∃ t, regularEval F.canonicalTopologicalData
      (normalizingNumeratorRegular F.canonicalTopologicalData σ L) t * P₀.denAt t ≠ 0) :
    RationalFamily π (permutedBlocks σ π) id (permutedParameter σ) :=
  P₀.scale (normalizingDenominatorRegular F.canonicalTopologicalData σ L e)
    (normalizingNumeratorRegular F.canonicalTopologicalData σ L) hb

theorem normalizedScale_denAt (L : Fin B.length → Fin B.length → ℂ[X])
    (e : Fin B.length → Fin B.length → ℂˣ × ℤ)
    (P₀ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (hb : ∃ t, regularEval F.canonicalTopologicalData
      (normalizingNumeratorRegular F.canonicalTopologicalData σ L) t * P₀.denAt t ≠ 0)
    (t : Fin B.length → ℂ) :
    (normalizedScale L e P₀ hb).denAt t =
      normalizingNumerator F.canonicalTopologicalData σ L t * P₀.denAt t := by
  rw [normalizedScale, RationalFamily.scale_denAt, regularEval_normalizingNumeratorRegular]

theorem normalizedScale_num (L : Fin B.length → Fin B.length → ℂ[X])
    (e : Fin B.length → Fin B.length → ℂˣ × ℤ)
    (P₀ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (hb : ∃ t, regularEval F.canonicalTopologicalData
      (normalizingNumeratorRegular F.canonicalTopologicalData σ L) t * P₀.denAt t ≠ 0)
    (t : Fin B.length → ℂ) :
    (normalizedScale L e P₀ hb).num t =
      normalizingDenominator F.canonicalTopologicalData σ L e t • P₀.num t := by
  rw [normalizedScale, RationalFamily.scale_num, regularEval_normalizingDenominatorRegular]

theorem isNormalizedPresentation_normalizedScale {L : Fin B.length → Fin B.length → ℂ[X]}
    {e : Fin B.length → Fin B.length → ℂˣ × ℤ}
    {P₀ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hL : IsInversionPairFactors.{uF, uV} F ψ ν σ π L e)
    (hP₀ : IsSelfDualUnnormalizedPresentation F ψ ν σ π P₀)
    (hb : ∃ t, regularEval F.canonicalTopologicalData
      (normalizingNumeratorRegular F.canonicalTopologicalData σ L) t * P₀.denAt t ≠ 0) :
    IsNormalizedPresentation F ψ ν σ π (normalizedScale L e P₀ hb) := by
  refine ⟨L, e, P₀, hL, hP₀, fun s => ?_⟩
  rw [normalizedScale_num, normalizedScale_denAt, smul_smul]

/-- Every block induction of irreducible admissible representations has a normalized
presentation, given presentations of the unnormalized operators and the pair factors. -/
theorem exists_isNormalizedPresentation (hunn : UnnormalizedPresentationExistence.{uF, uV})
    (hpair : InversionPairFactorsExistence.{uF, uV})
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (σ : Equiv.Perm (Fin B.length)) :
    ∃ P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsNormalizedPresentation F ψ ν σ π P := by
  obtain ⟨L, e, hL⟩ := hpair p F ψ ν N B π hπ σ
  obtain ⟨P₀, hP₀⟩ := hunn p F ψ ν N B π hπ σ
  exact ⟨_, isNormalizedPresentation_normalizedScale hL hP₀
    (exists_normalizingNumerator_mul_denAt_ne_zero hL hP₀)⟩

end Existence

/-! ### Composition -/

section Composition

variable {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
  {σ σ' : Equiv.Perm (Fin B.length)}

set_option maxHeartbeats 1000000 in
/-- The cocycle relation for normalized presentations, stated with the composite
presentation `P₁.compose Q h`. -/
theorem normalized_cocycle_compose (hcoc : NormalizedCocycleStatement.{uF, uV})
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    {P₁ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {Q : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) σ' (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) σ')}
    {P₃ : RationalFamily π (permutedBlocks (σ' * σ) π) id (permutedParameter (σ' * σ))}
    (hP₁ : IsNormalizedPresentation F ψ ν σ π P₁)
    (hQ : IsNormalizedPresentation F ψ ν (B := permutedShape B σ) σ' (permutedBlocks σ π) Q)
    (hP₃ : IsNormalizedPresentation F ψ ν (σ' * σ) π P₃)
    (h : ∃ t, P₁.denAt t * Q.denAt (permutedParameter σ t) ≠ 0) (t : Fin B.length → ℂ) :
    P₃.denAt t • (P₁.compose Q h).num t = (P₁.compose Q h).denAt t • P₃.num t := by
  have h2 := hcoc p F ψ ν N B π hπ σ σ' P₁ Q P₃
  have h3 := h2 hP₁
  have h4 := h3 hQ
  have h5 := h4 hP₃
  have hc := h5 t
  have hd := RationalFamily.compose_denAt P₁ Q h t
  have hn := RationalFamily.compose_num P₁ Q h t
  exact (congrArg (P₃.denAt t • ·) hn).trans
    (hc.trans (congrArg (· • P₃.num t) hd.symm))

set_option maxHeartbeats 1000000 in
/-- Normalized presentations of `N(σ, π, ·)` regular at `s` and of `N(σ', σπ, ·)` regular
at `σs` compose to a normalized presentation of `N(σ'σ, π, ·)` regular at `s` whose value at
`s` is the composite of the two values. -/
theorem exists_normalized_compose (hcoc : NormalizedCocycleStatement.{uF, uV})
    (hunn : UnnormalizedPresentationExistence.{uF, uV})
    (hpair : InversionPairFactorsExistence.{uF, uV})
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    {P₁ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {Q : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) σ' (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) σ')}
    (hP₁ : IsNormalizedPresentation F ψ ν σ π P₁)
    (hQ : IsNormalizedPresentation F ψ ν (B := permutedShape B σ) σ' (permutedBlocks σ π) Q)
    {s : Fin B.length → ℂ} (hs₁ : P₁.IsRegularAt s)
    (hsQ : Q.IsRegularAt (permutedParameter σ s)) :
    ∃ P : RationalFamily π (permutedBlocks (σ' * σ) π) id (permutedParameter (σ' * σ)),
      IsNormalizedPresentation F ψ ν (σ' * σ) π P ∧ P.IsRegularAt s ∧
        P.value s = (Q.value (permutedParameter σ s)).comp (P₁.value s) := by
  obtain ⟨L, e, hL⟩ := hpair p F ψ ν N B π hπ (σ' * σ)
  obtain ⟨P₀, hP₀⟩ := hunn p F ψ ν N B π hπ (σ' * σ)
  have hb := exists_normalizingNumerator_mul_denAt_ne_zero hL hP₀
  have hP₃ := isNormalizedPresentation_normalizedScale hL hP₀ hb
  have h : ∃ t, P₁.denAt t * Q.denAt (permutedParameter σ t) ≠ 0 :=
    ⟨s, mul_ne_zero hs₁ hsQ⟩
  refine ⟨P₁.compose Q h, ⟨L, e, P₀, hL, hP₀, fun t => ?_⟩, ?_,
    RationalFamily.compose_value P₁ Q h s⟩
  · have hc := normalized_cocycle_compose hcoc hπ hP₁ hQ hP₃ h t
    have hd := normalizedScale_denAt L e P₀ hb t
    have hn := normalizedScale_num L e P₀ hb t
    exact smul_relation_of_cocycle hc hd hn
  · exact ne_of_eq_of_ne (RationalFamily.compose_denAt P₁ Q h s) (mul_ne_zero hs₁ hsQ)

set_option maxHeartbeats 1000000 in
/-- The cocycle relation for values: for normalized presentations of `N(σ, π, ·)`,
`N(σ', σπ, ·)` and `N(σ'σ, π, ·)` regular at `s`, `σs` and `s`, the value of the third is
the composite of the values of the first two. -/
theorem value_eq_comp_of_normalized (hcoc : NormalizedCocycleStatement.{uF, uV})
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    {P₁ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {Q : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) σ' (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) σ')}
    {P₃ : RationalFamily π (permutedBlocks (σ' * σ) π) id (permutedParameter (σ' * σ))}
    (hP₁ : IsNormalizedPresentation F ψ ν σ π P₁)
    (hQ : IsNormalizedPresentation F ψ ν (B := permutedShape B σ) σ' (permutedBlocks σ π) Q)
    (hP₃ : IsNormalizedPresentation F ψ ν (σ' * σ) π P₃)
    {s : Fin B.length → ℂ} (hs₁ : P₁.IsRegularAt s)
    (hsQ : Q.IsRegularAt (permutedParameter σ s)) (hs₃ : P₃.IsRegularAt s) :
    P₃.value s = (Q.value (permutedParameter σ s)).comp (P₁.value s) := by
  have h : ∃ t, P₁.denAt t * Q.denAt (permutedParameter σ t) ≠ 0 :=
    ⟨s, mul_ne_zero hs₁ hsQ⟩
  have hD : (P₁.compose Q h).IsRegularAt s :=
    ne_of_eq_of_ne (RationalFamily.compose_denAt P₁ Q h s) (mul_ne_zero hs₁ hsQ)
  have h1 : P₃.value s = (P₁.compose Q h).value s :=
    inv_smul_eq_of_cocycle (normalized_cocycle_compose hcoc hπ hP₁ hQ hP₃ h s) hs₃ hD
  exact h1.trans (RationalFamily.compose_value P₁ Q h s)

end Composition

end Langlands.NormalizedIntertwining
