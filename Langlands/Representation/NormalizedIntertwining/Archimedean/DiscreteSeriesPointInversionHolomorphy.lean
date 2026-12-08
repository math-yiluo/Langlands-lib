import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexDiscreteSeriesAdjacentHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointNormalizedComposition
import Langlands.Representation.NormalizedIntertwining.Archimedean.IdentityPresentation

/-! # Inversion inequalities for discrete series holomorphy -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

/-- Holomorphy of adjacent discrete series swaps when the exchanged real
parameter difference belongs to a prescribed region. -/
def DiscreteSeriesAdjacentInversionHolomorphyFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) (D : Set ℝ) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
    ∀ (i j : Fin B.length), i.val + 1 = j.val →
      ∀ s : Fin B.length → ℂ, (s i - s j).re ∈ D →
        IsNormalizedHolomorphicAt S a (Equiv.swap i j) π s

/-- Holomorphy of discrete series intertwiners when every real inversion
parameter difference belongs to the prescribed region. -/
def DiscreteSeriesInversionHolomorphyFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) (D : Set ℝ) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ, (s ij.1 - s ij.2).re ∈ D) →
        IsNormalizedHolomorphicAt S a σ π s

variable [BorelSpace F]

set_option backward.isDefEq.respectTransparency false in
private theorem discreteSeries_normalizedHolomorphicAt_mul
    (hI : InducedDeepConeIntegrabilityFor F) (hC : LengthAdditiveDiscreteSeriesCocycleFor F S)
    {a : Fˣ} (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    {N : ℕ} {B : BlockShape N} {π : Blocks F B}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x)
    {σ τ : Equiv.Perm (Fin B.length)}
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    {ds : Fin B.length → List S.Param} (hds : IsBlockParameters S π ds)
    (hnum : normalizingNumerator S (τ * σ) ds 0 ≠ 0) {s : Fin B.length → ℂ}
    (hP : IsNormalizedHolomorphicAt S a σ π s)
    (hQ : IsNormalizedHolomorphicAt S a (B := permutedShape B σ) τ
      (permutedBlocks σ π) (permutedParameter σ s)) :
    IsNormalizedHolomorphicAt S a (τ * σ) π s := by
  obtain ⟨P, hP, hPs⟩ := hP
  obtain ⟨Q, hQ, hQs⟩ := hQ
  have ⟨_, P₀, _, hP₀, _⟩ := hP
  have ⟨_, Q₀, _, hQ₀, _⟩ := hQ
  let hadm (i : Fin (permutedShape B σ).length) := (hπ (σ⁻¹ i)).1.2
  obtain ⟨u, hP₀u, hQ₀u, hU⟩ := exists_compPermuted_isUnnormalizedPresentation hI
    (fun i => (hπ i).1) hlen hP₀ hQ₀
  let U := P₀.compPermuted Q₀ hadm hP₀u hQ₀u
  have hopen : IsOpen {t | normalizingNumerator S (τ * σ) ds t ≠ 0} :=
    isOpen_ne_fun (normalizingNumerator_differentiable _ ds).continuous continuous_const
  have hDense := dense_ne_zero_of_differentiable U.den_differentiable U.den_ne_zero
  obtain ⟨t, hUt, hnt⟩ := hDense.exists_mem_open hopen ⟨0, hnum⟩
  have h : ∃ t, normalizingNumerator S (τ * σ) ds t ≠ 0 ∧ U.IsRegularAt t := ⟨t, hnt, hUt⟩
  let R := normalizePresentation U hε h
  have hR : IsNormalizedPresentation S a (τ * σ) π R :=
    normalizePresentation_isNormalized hds hU hε h
  let W := P.compPermuted Q hadm hPs hQs
  refine ⟨W, isNormalizedPresentation_of_cleared_eq hε hR (fun t => ?_), mul_ne_zero hPs hQs⟩
  exact Subtype.ext (hC a N B π hπ σ τ hlen P Q R hP hQ hR t)

/-- The inversion bounds for a permutation pass to the factors in a
length-additive decomposition into adjacent transpositions. -/
theorem discreteSeries_inversionHolomorphy_of_adjacent
    (hI : InducedDeepConeIntegrabilityFor F) (hC : LengthAdditiveDiscreteSeriesCocycleFor F S)
    (hDisc : ∀ x, S.IsDiscrete x → S.exponentRe x = 0)
    (hε : ∀ a xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hnum : ∀ {l : ℕ} (σ : Equiv.Perm (Fin l)) (ds : Fin l → List S.Param),
      (∀ i p, p ∈ ds i → S.exponentRe p = 0) → normalizingNumerator S σ ds 0 ≠ 0)
    {D : Set ℝ} (hAdj : DiscreteSeriesAdjacentInversionHolomorphyFor F S D) :
    DiscreteSeriesInversionHolomorphyFor F S D := by
  intro a N B π hπ σ s hs
  generalize hk : permutationInversionCount B.length σ = k
  induction k using Nat.strong_induction_on generalizing B with
  | h k ih =>
    have ht (i : Fin B.length) : IsTemperedBlock S (π i) := by
      obtain ⟨_, p, hp, hpDisc, _⟩ := (hπ i).2
      refine ⟨[p], hp, fun q hq => ?_⟩
      obtain rfl := List.mem_singleton.mp hq
      exact hDisc _ hpDisc
    obtain ⟨ds, hds, hz⟩ := exists_temperedBlockParameters S ht
    by_cases hσ : σ = 1
    · subst σ
      exact normalizedHolomorphicAt_one S a π s hds
    obtain ⟨i, j, hij, hd⟩ := PositiveSpherical.exists_adjacent_descent hσ
    let v := Equiv.swap i j
    let u := σ * v
    have huv : u * v = σ := by simp [u, v, mul_assoc]
    have hcount : permutationInversionCount B.length u + 1 = permutationInversionCount B.length σ :=
      permutationInversionCount_mul_simpleReflection hij.symm hd
    have hlen : permutationInversionCount B.length (u * v) =
        permutationInversionCount B.length u + permutationInversionCount B.length v := by
      rw [huv, show permutationInversionCount B.length v = 1 from
        permutationInversionCount_simpleReflection hij.symm, hcount]
    have hijlt : i < j := by omega
    have hpair : (i, j) ∈ permutationInversions B.length σ :=
      (mem_permutationInversions_iff _ _ _).mpr ⟨hijlt, hd⟩
    have hfirst := hAdj a N B π hπ i j hij.symm s (hs _ hpair)
    have hdesc : permutationInversionCount B.length u < k := by omega
    have hs' (ab) (hab : ab ∈ permutationInversions B.length u) :
        (permutedParameter v s ab.1 - permutedParameter v s ab.2).re ∈ D := by
      refine hs (v.symm ab.1, v.symm ab.2) ?_
      rw [← huv, (permutationInversions_mul_of_length_additive u v hlen).1]
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨ab, hab, rfl⟩)
    have hsecond := ih _ hdesc (B := permutedShape B v) (π := permutedBlocks v π)
      (fun l => hπ (v⁻¹ l)) u (permutedParameter v s) hs' rfl
    exact huv ▸ discreteSeries_normalizedHolomorphicAt_mul hI hC (hε a)
      hπ hlen hds (hnum _ ds hz) hfirst hsecond

/-- The complex inversion half-plane and the real reduction to its adjacent
half-plane counterpart. -/
def DiscreteSeriesInversionHalfPlaneStatement : Prop :=
  DiscreteSeriesInversionHolomorphyFor ℂ complexParameterSystem {r | -1 < r} ∧
    (DiscreteSeriesAdjacentInversionHolomorphyFor ℝ realParameterSystem {r | -1 < r} →
      DiscreteSeriesInversionHolomorphyFor ℝ realParameterSystem {r | -1 < r})

theorem discreteSeriesInversionHalfPlane : DiscreteSeriesInversionHalfPlaneStatement := by
  constructor
  · refine discreteSeries_inversionHolomorphy_of_adjacent inducedDeepConeIntegrability.2
      lengthAdditiveDiscreteSeriesCocycle.2 (fun _ hx => hx) complexPairEpsilon_differentiable
      (fun σ ds hz => (complexNormalizingFactors_ne_zero_of_tempered σ ds 0 hz).1 (by simp)) ?_
    intro a N B π hπ i j hij s hs
    exact complexDiscreteSeriesAdjacentHolomorphy a N B π hπ i j hij.symm s hs
  · exact discreteSeries_inversionHolomorphy_of_adjacent inducedDeepConeIntegrability.1
      lengthAdditiveDiscreteSeriesCocycle.1 (fun _ hx => hx.1) realPairEpsilon_differentiable
      (fun σ ds hz => (realNormalizingFactors_ne_zero_of_tempered σ ds 0 hz).1 (by simp))

end Langlands.NormalizedIntertwining.Archimedean
