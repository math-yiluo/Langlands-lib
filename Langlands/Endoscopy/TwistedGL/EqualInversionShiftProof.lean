import Langlands.Endoscopy.TwistedGL.EqualInversionShiftStatement
import Langlands.Representation.NormalizedIntertwining.TemperedHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.NormalizedValueUniqueness
import Langlands.Representation.NormalizedIntertwining.AdjacentNormalizedCancellation
import Langlands.Representation.NormalizedIntertwining.HolomorphyOnInversions

/-!
# Normalized values at parameters with equal differences across inversions

For tempered irreducible admissible blocks, the values of `N(σ, π, ·)` at two parameters
whose differences agree, with nonnegative real part, on every inverted pair of `σ` act by
the same operator on restrictions to the maximal compact subgroup. The proof is by
induction on the number of inversions; the adjacent case compares both values with one
presentation pulled back from the active one-variable slice. See the paired Markdown.
-/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear HarmonicAnalysis NormalizedIntertwining MeasureTheory

universe u v

section Combinatorics

private theorem inversionCount_descent {m : ℕ} (σ : Equiv.Perm (Fin m)) {i j : Fin m}
    (hij : j.val = i.val + 1) (hd : σ j < σ i) :
    permutationInversionCount m (σ * Equiv.swap i j) < permutationInversionCount m σ := by
  have h := permutationInversionCount_mul_simpleReflection hij.symm hd
  exact h ▸ Nat.lt_succ_self _

private theorem mem_inversions_swap_of_descent {m : ℕ} (σ : Equiv.Perm (Fin m)) {i j : Fin m}
    (hij : j.val = i.val + 1) (hd : σ j < σ i) {ab : Fin m × Fin m}
    (hab : ab ∈ permutationInversions m (σ * Equiv.swap i j)) :
    (Equiv.swap i j ab.1, Equiv.swap i j ab.2) ∈ permutationInversions m σ := by
  let τ := Equiv.swap i j
  have he : (σ * τ) * τ = σ := by simp [τ, mul_assoc]
  have hlen : permutationInversionCount m ((σ * τ) * τ) =
      permutationInversionCount m (σ * τ) + permutationInversionCount m τ := by
    rw [he]
    exact (permutationInversionCount_mul_simpleReflection hij.symm hd).symm.trans
      (congrArg (permutationInversionCount m (σ * τ) + ·)
        (permutationInversionCount_simpleReflection hij.symm).symm)
  rw [← he, (permutationInversions_mul_of_length_additive (σ * τ) τ hlen).1]
  exact Finset.mem_union_right _ (Finset.mem_map.2 ⟨ab, hab, by
    simp [permutationOnPairs, τ]
    rfl⟩)

end Combinatorics

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {N : ℕ}

/-- The value of `N(1, π, t)` is the identity of `I(π, t)`. -/
theorem normalizedValue_one_apply {B : BlockShape N}
    {π : Blocks.{u, max u v} F.canonicalTopologicalData B}
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    {t : Fin B.length → ℂ}
    {A : InducedMap F.canonicalTopologicalData B π t (permutedBlocks 1 π)
      (permutedParameter 1 t)}
    (hA : IsNormalizedValue.{u, v} F ψ ν 1 π t A)
    (f : induced F.canonicalTopologicalData B π t) : A f = f := by
  let := F.canonicalTopologicalData.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  obtain ⟨P₀, hP₀⟩ := unnormalizedPresentationExistence_proof.{u, v} p F ψ ν N B π hπ 1
  have hN : IsNormalizedPresentation.{u, v} F ψ ν 1 π P₀ := by
    refine ⟨0, fun _ _ => (1, 0), P₀, ?_, hP₀, ?_⟩
    · intro ij hij
      simp [permutationInversions_one] at hij
    · intro s
      simp [normalizingNumerator, normalizingDenominator, permutationInversions_one]
  obtain ⟨c, hc⟩ := hP₀
  have h := hc t (by simp [permutationInversions_one])
  rw [hA.unique ⟨P₀, hN, h.1, rfl⟩]
  exact intertwiningIntegral_one_apply h.2 f

set_option maxHeartbeats 1600000 in
/-- For an adjacent exchange `σ = (i j)` of blocks, if `N(σ, π, ·)` is holomorphic on the
active slice at the difference `s_i - s_j = t_i - t_j`, the values of `N(σ, π, ·)` at `s` and
at `t` act by the same operator on restrictions to the maximal compact subgroup. -/
theorem adjacent_normalizedValue_compactRestriction_eq {B : BlockShape N}
    {π : Blocks.{u, max u v} F.canonicalTopologicalData B}
    {i j : Fin B.length} (hij : j.val = i.val + 1) {s t : Fin B.length → ℂ}
    (hst : t i - t j = s i - s j)
    (hhol : IsNormalizedHolomorphicAt.{u, v} F ψ ν (Equiv.swap i j) π
      (adjacentSlice i (adjacentDifference i j s)))
    {A : InducedMap F.canonicalTopologicalData B π t (permutedBlocks (Equiv.swap i j) π)
      (permutedParameter (Equiv.swap i j) t)}
    {R : InducedMap F.canonicalTopologicalData B π s (permutedBlocks (Equiv.swap i j) π)
      (permutedParameter (Equiv.swap i j) s)}
    (hA : IsNormalizedValue.{u, v} F ψ ν (Equiv.swap i j) π t A)
    (hR : IsNormalizedValue.{u, v} F ψ ν (Equiv.swap i j) π s R)
    (f : induced F.canonicalTopologicalData B π t) (g : induced F.canonicalTopologicalData B π s)
    (hfg : compactRestriction f = compactRestriction g) :
    compactRestriction (A f) = compactRestriction (R g) := by
  let T := F.canonicalTopologicalData
  let := T.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  have hBorel : BorelSpace F.Carrier := ⟨rfl⟩
  have hinversion : (i, j) ∈ permutationInversions B.length (Equiv.swap i j) := by
    rw [permutationInversions_adjacentSwap hij.symm]
    exact Finset.mem_singleton_self _
  obtain ⟨P, hP, hregP⟩ := hhol
  obtain ⟨L, e, U, hLe, hU, hcleared⟩ := hP
  have hL : L i j ≠ 0 := IsBlockPairLPolynomial.ne_zero (hLe (i, j) hinversion).1
  have hreg : ∃ z, P.IsRegularAt (adjacentSlice i z) := ⟨_, hregP⟩
  let S := P.adjacentSliceRestriction hreg
  have hS : S.IsAdjacentSliceNormalization U L e := by
    intro z
    dsimp only
    rw [show S.denAt z = _ from P.adjacentSliceRestriction_denAt hreg z]
    exact hcleared (adjacentSlice i z)
  let P' := S.adjacentNormalizedSlicePullback U hBorel hij hU hL hS
  have hP' : IsNormalizedPresentation.{u, v} F ψ ν (Equiv.swap i j) π P' :=
    ⟨L, e, U, hLe, hU, S.adjacentNormalizedSlicePullback_cleared U hBorel hij hU hL hS⟩
  have hden (x : Fin B.length → ℂ) :
      P'.denAt x = P.denAt (adjacentSlice i (adjacentDifference i j x)) :=
    (RationalFamily.adjacentNormalizedSlicePullback_denAt S U hBorel hij hU hL hS x).trans
      (P.adjacentSliceRestriction_denAt hreg _)
  have hdiff : adjacentDifference i j t = adjacentDifference i j s := funext fun _ => hst
  have hregs : P'.IsRegularAt s := by
    change P'.denAt s ≠ 0
    rw [hden]
    exact hregP
  have hregt : P'.IsRegularAt t := by
    change P'.denAt t ≠ 0
    rw [hden, hdiff]
    exact hregP
  have hval (x : Fin B.length → ℂ) (h : induced T B π x) :
      compactRestriction (P'.value x h) =
        (P.denAt (adjacentSlice i (adjacentDifference i j x)))⁻¹ •
          S.chartNumerator (parameterPoint T (adjacentDifference i j x))
            (compactRestriction h) := by
    change compactRestriction (((P'.denAt x)⁻¹ • P'.num x) h) = _
    rw [Representation.IntertwiningMap.smul_apply, map_smul, P'.chart, hden]
    congr 1
    simp only [P', RationalFamily.adjacentNormalizedSlicePullback,
      RationalFamily.adjacentSlicePullback_chartNumerator]
    rfl
  rw [hA.unique ⟨P', hP', hregt, rfl⟩, hR.unique ⟨P', hP', hregs, rfl⟩, hval, hval, hdiff, hfg]

/-- The adjacent case for tempered blocks: the slice point has the same nonnegative real
difference, so tempered holomorphy applies there. -/
theorem adjacent_tempered_compactRestriction_eq {B : BlockShape N}
    {π : Blocks.{u, max u v} F.canonicalTopologicalData B}
    (hπ : ∀ k, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π k).representation ∧ (π k).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (π k).representation)
    {i j : Fin B.length} (hij : j.val = i.val + 1) {s t : Fin B.length → ℂ}
    (hst : t i - t j = s i - s j) (hs : 0 ≤ (s i - s j).re)
    {A : InducedMap F.canonicalTopologicalData B π t (permutedBlocks (Equiv.swap i j) π)
      (permutedParameter (Equiv.swap i j) t)}
    {R : InducedMap F.canonicalTopologicalData B π s (permutedBlocks (Equiv.swap i j) π)
      (permutedParameter (Equiv.swap i j) s)}
    (hA : IsNormalizedValue.{u, v} F ψ ν (Equiv.swap i j) π t A)
    (hR : IsNormalizedValue.{u, v} F ψ ν (Equiv.swap i j) π s R)
    (f : induced F.canonicalTopologicalData B π t) (g : induced F.canonicalTopologicalData B π s)
    (hfg : compactRestriction f = compactRestriction g) :
    compactRestriction (A f) = compactRestriction (R g) := by
  have hne : i ≠ j := fun h => by
    subst h
    omega
  have hhol : IsNormalizedHolomorphicAt.{u, v} F ψ ν (Equiv.swap i j) π
      (adjacentSlice i (adjacentDifference i j s)) := by
    refine (temperedHolomorphy.{u, v} p F ψ ν N B π hπ (Equiv.swap i j) _ ?_).1
    intro ab hab
    rw [permutationInversions_swap_adjacent hij, Finset.mem_singleton] at hab
    subst ab
    have h := congrFun (adjacentDifference_slice hne (adjacentDifference i j s)) ()
    change (adjacentSlice i (adjacentDifference i j s) i -
      adjacentSlice i (adjacentDifference i j s) j) = s i - s j at h
    change 0 ≤ (adjacentSlice i (adjacentDifference i j s) i -
      adjacentSlice i (adjacentDifference i j s) j).re
    rw [h]
    exact hs
  exact adjacent_normalizedValue_compactRestriction_eq hij hst hhol hA hR f g hfg

set_option maxHeartbeats 3000000 in
/-- For tempered irreducible admissible blocks, let `s` and `t` have the same differences
`s_a - s_b = t_a - t_b` on every inverted pair `(a, b)` of `σ`, with nonnegative real parts.
Then the values of `N(σ, π, ·)` at `t` and at `s` act by the same operator on restrictions to
the maximal compact subgroup. -/
theorem normalizedValue_compactRestriction_eq_of_inversionDifferences {B : BlockShape N}
    (π : Blocks.{u, max u v} F.canonicalTopologicalData B)
    (hπ : ∀ k, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π k).representation ∧ (π k).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (π k).representation)
    (σ : Equiv.Perm (Fin B.length)) (s t : Fin B.length → ℂ)
    (hst : ∀ ab ∈ permutationInversions B.length σ,
      t ab.1 - t ab.2 = s ab.1 - s ab.2 ∧ 0 ≤ (s ab.1 - s ab.2).re)
    {A : InducedMap F.canonicalTopologicalData B π t (permutedBlocks σ π) (permutedParameter σ t)}
    {R : InducedMap F.canonicalTopologicalData B π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : IsNormalizedValue.{u, v} F ψ ν σ π t A) (hR : IsNormalizedValue.{u, v} F ψ ν σ π s R)
    (f : induced F.canonicalTopologicalData B π t) (g : induced F.canonicalTopologicalData B π s)
    (hfg : compactRestriction f = compactRestriction g) :
    compactRestriction (A f) = compactRestriction (R g) := by
  suffices H : ∀ k (B : BlockShape N) (π : Blocks.{u, max u v} F.canonicalTopologicalData B),
      (∀ k, letI := F.canonicalTopologicalData.topology
        Representation.IsIrreducible (π k).representation ∧ (π k).IsAdmissible ∧
          F.canonicalTopologicalData.IsTempered (π k).representation) →
      ∀ σ : Equiv.Perm (Fin B.length), permutationInversionCount B.length σ = k →
      ∀ s t : Fin B.length → ℂ,
      (∀ ab ∈ permutationInversions B.length σ,
        t ab.1 - t ab.2 = s ab.1 - s ab.2 ∧ 0 ≤ (s ab.1 - s ab.2).re) →
      ∀ (A : InducedMap F.canonicalTopologicalData B π t (permutedBlocks σ π)
          (permutedParameter σ t))
        (R : InducedMap F.canonicalTopologicalData B π s (permutedBlocks σ π)
          (permutedParameter σ s)),
      IsNormalizedValue.{u, v} F ψ ν σ π t A → IsNormalizedValue.{u, v} F ψ ν σ π s R →
      ∀ (f : induced F.canonicalTopologicalData B π t)
        (g : induced F.canonicalTopologicalData B π s),
      compactRestriction f = compactRestriction g →
      compactRestriction (A f) = compactRestriction (R g) from
    H _ B π hπ σ rfl s t hst A R hA hR f g hfg
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro B π hπ σ hk s t hst A R hA hR f g hfg
    have hirr (k : Fin B.length) : letI := F.canonicalTopologicalData.topology
        Representation.IsIrreducible (π k).representation ∧ (π k).IsAdmissible :=
      ⟨(hπ k).1, (hπ k).2.1⟩
    by_cases hσ : σ = 1
    · subst hσ
      rw [normalizedValue_one_apply hirr hA f, normalizedValue_one_apply hirr hR g]
      exact hfg
    obtain ⟨i, j, hij, hd⟩ := Langlands.GeneralLinear.PositiveSpherical.exists_adjacent_descent hσ
    have hlt : i < j := by omega
    have hinv : (i, j) ∈ permutationInversions B.length σ :=
      (mem_permutationInversions_iff _ _ _).2 ⟨hlt, hd⟩
    have hdesc : permutationInversionCount B.length (σ * Equiv.swap i j) < k :=
      hk ▸ inversionCount_descent σ hij hd
    have hst' (ab) (hab : ab ∈ permutationInversions B.length (σ * Equiv.swap i j)) :
        permutedParameter (Equiv.swap i j) t ab.1 - permutedParameter (Equiv.swap i j) t ab.2 =
            permutedParameter (Equiv.swap i j) s ab.1 -
              permutedParameter (Equiv.swap i j) s ab.2 ∧
          0 ≤ (permutedParameter (Equiv.swap i j) s ab.1 -
            permutedParameter (Equiv.swap i j) s ab.2).re := by
      have h := hst _ (mem_inversions_swap_of_descent σ hij hd hab)
      simpa only [permutedParameter, Equiv.Perm.inv_def, Equiv.symm_swap] using h
    obtain ⟨hij_eq, hij_re⟩ := hst (i, j) hinv
    -- `σ = ρ * (i j)` with `ρ = σ * (i j)` of smaller length.
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = σ * Equiv.swap i j := ⟨_, rfl⟩
    have hσρ : σ = ρ * Equiv.swap i j := by
      rw [hρ, mul_assoc, Equiv.swap_mul_self, mul_one]
    subst hσρ
    rw [← hρ] at hdesc hst'
    -- Values of the adjacent exchange at `t` and `s`.
    have hadj (x : Fin B.length → ℂ) (hx : 0 ≤ (x i - x j).re) :
        IsNormalizedHolomorphicAt.{u, v} F ψ ν (Equiv.swap i j) π x := by
      refine (temperedHolomorphy.{u, v} p F ψ ν N B π hπ (Equiv.swap i j) x ?_).1
      intro ab hab
      rw [permutationInversions_swap_adjacent hij, Finset.mem_singleton] at hab
      subst ab
      exact hx
    obtain ⟨P₁, hP₁, hP₁t⟩ := hadj t (by rw [hij_eq]; exact hij_re)
    obtain ⟨P₂, hP₂, hP₂s⟩ := hadj s hij_re
    -- Values of `N(ρ, (i j)π, ·)` at `(i j)t` and `(i j)s`.
    have hπ' (a : Fin (permutedShape B (Equiv.swap i j)).length) :=
      hπ ((Equiv.swap i j)⁻¹ a)
    have hρhol (x : Fin B.length → ℂ)
        (hx : ∀ ab ∈ permutationInversions B.length ρ,
          0 ≤ (permutedParameter (Equiv.swap i j) x ab.1 -
            permutedParameter (Equiv.swap i j) x ab.2).re) :
        IsNormalizedHolomorphicAt.{u, v} F ψ ν (B := permutedShape B (Equiv.swap i j)) ρ
          (permutedBlocks (Equiv.swap i j) π) (permutedParameter (Equiv.swap i j) x) :=
      (temperedHolomorphy.{u, v} p F ψ ν N (permutedShape B (Equiv.swap i j))
        (permutedBlocks (Equiv.swap i j) π) hπ' ρ (permutedParameter (Equiv.swap i j) x) hx).1
    obtain ⟨Q₁, hQ₁, hQ₁t⟩ := hρhol t fun ab hab => by
      rw [(hst' ab hab).1]
      exact (hst' ab hab).2
    obtain ⟨Q₂, hQ₂, hQ₂s⟩ := hρhol s fun ab hab => (hst' ab hab).2
    obtain ⟨C₁, hC₁, hC₁t, hcomp₁⟩ := exists_normalized_compose normalizedCocycle.{u, v}
      unnormalizedPresentationExistence_proof.{u, v} inversionPairFactorsExistence.{u, v}
      hirr hP₁ hQ₁ hP₁t hQ₁t
    obtain ⟨C₂, hC₂, hC₂s, hcomp₂⟩ := exists_normalized_compose normalizedCocycle.{u, v}
      unnormalizedPresentationExistence_proof.{u, v} inversionPairFactorsExistence.{u, v}
      hirr hP₂ hQ₂ hP₂s hQ₂s
    rw [hA.unique ⟨C₁, hC₁, hC₁t, rfl⟩, hR.unique ⟨C₂, hC₂, hC₂s, rfl⟩, hcomp₁, hcomp₂]
    -- The adjacent step, then the induction hypothesis for `ρ`.
    have h₁ : compactRestriction (P₁.value t f) = compactRestriction (P₂.value s g) :=
      adjacent_tempered_compactRestriction_eq hπ hij hij_eq hij_re
        ⟨P₁, hP₁, hP₁t, rfl⟩ ⟨P₂, hP₂, hP₂s, rfl⟩ f g hfg
    exact ih _ hdesc (permutedShape B (Equiv.swap i j)) (permutedBlocks (Equiv.swap i j) π) hπ'
      ρ rfl (permutedParameter (Equiv.swap i j) s) (permutedParameter (Equiv.swap i j) t) hst'
      _ _ ⟨Q₁, hQ₁, hQ₁t, rfl⟩ ⟨Q₂, hQ₂, hQ₂s, rfl⟩ (P₁.value t f) (P₂.value s g) h₁

set_option maxHeartbeats 1600000 in
/-- The Library statement `EqualInversionShiftStatement`: on tempered blocks, both
normalized values exist and are unique, and a shift equal across every inverted pair
leaves the normalized operator unchanged in the compact picture. -/
theorem equalInversionShift : EqualInversionShiftStatement.{u, v} := by
  intro p _ F ψ ν N B π hπ σ s hs
  have hhol (x : Fin B.length → ℂ) (hx : ∀ ij ∈ permutationInversions B.length σ,
      x ij.1 = x ij.2) :
      ∃! A, IsNormalizedValue.{u, v} F ψ ν σ π x A := by
    obtain ⟨P, hP, hPx⟩ := (temperedHolomorphy.{u, v} p F ψ ν N B π hπ σ x fun ij hij => by
      simp [hx ij hij]).1
    exact ⟨P.value x, ⟨P, hP, hPx, rfl⟩, fun A' hA' => hA'.unique ⟨P, hP, hPx, rfl⟩⟩
  refine ⟨hhol 0 fun _ _ => rfl, hhol s hs, fun A R hA hR f => ?_⟩
  apply compactRestriction_injective (permutedParameter σ s)
  rw [compactRestriction_extendParameterEquiv]
  refine (normalizedValue_compactRestriction_eq_of_inversionDifferences π hπ σ s 0
    (fun ij hij => ⟨?_, ?_⟩) hA hR f _ (compactRestriction_extendParameterEquiv 0 s f).symm).symm
  · simp [hs ij hij]
  · simp [hs ij hij]

end Langlands.Endoscopy.TwistedGL
