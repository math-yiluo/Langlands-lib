import Langlands.Analysis.SeveralComplex.EntireIdentity
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactWeights
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizePresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedParameters
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedStrictEqualReduction

/-! # Transfer of strict-cone nonvanishing through scalar normalization -/

noncomputable section

open Set Filter
open scoped Topology

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis
  Langlands.Analysis.SeveralComplex

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {π : Blocks F B}

section ChartComparison

variable {ι : Type} [Fintype ι] {B' : BlockShape N} {π' : Blocks F B'}
  {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}

/-- A cleared equality of weighted numerators extends from a nonempty open set to every
parameter, by applying the identity theorem to each compact chart evaluation. -/
theorem MeromorphicFamily.weighted_num_eq_of_nonempty_open
    (P Q : MeromorphicFamily π π' θ θ') {α β : (ι → ℂ) → ℂ}
    (hα : Differentiable ℂ α) (hβ : Differentiable ℂ β)
    {V : Set (ι → ℂ)} (hV : IsOpen V) (hne : V.Nonempty)
    (h : ∀ t ∈ V, α t • P.num t = β t • Q.num t) :
    ∀ t, α t • P.num t = β t • Q.num t := by
  obtain ⟨c, hc⟩ := hne
  intro s
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  apply compactRestriction_injective (θ' s)
  funext k m
  let l (t : ι → ℂ) := α t * P.chartNumerator t (compactRestriction f) k m
  let r (t : ι → ℂ) := β t * Q.chartNumerator t (compactRestriction f) k m
  have heval (T : MeromorphicFamily π π' θ θ') (t : ι → ℂ) (v : inducedKFinite π (θ t))
      (a : ℂ) :
      compactRestriction ((a • T.num t).1 v) k m =
        a * T.chartNumerator t (compactRestriction v) k m := by
    change compactRestriction (a • (T.num t).1 v) k m = _
    rw [map_smul, T.chart]
    rfl
  have he (t : ι → ℂ) (ht : t ∈ V) : l t = r t := by
    let v := changeExponents B π (θ s) (θ t) f
    have hv := congrArg (fun A : InducedMap π (θ t) π' (θ' t) =>
      compactRestriction (A.1 v) k m) (h t ht)
    have hp := (heval P t v (α t)).symm.trans (hv.trans (heval Q t v (β t)))
    simpa only [v, compactRestriction_changeExponents] using hp
  have hd : Differentiable ℂ (fun t => l t - r t) :=
    (hα.mul (P.chartNumerator_differentiable (compactRestriction f) k m)).sub
      (hβ.mul (Q.chartNumerator_differentiable (compactRestriction f) k m))
  have hz : (fun t => l t - r t) = 0 := eq_zero_of_eventuallyEq_zero hd
    (Filter.eventually_of_mem (hV.mem_nhds hc) fun t ht => sub_eq_zero.mpr (he t ht))
  have hs : l s = r s := sub_eq_zero.mp (congrFun hz s)
  exact (heval P s f (α s)).trans (hs.trans (heval Q s f (β s)).symm)

/-- An entire denominator that is nonzero somewhere can be canceled from a cleared
identity of weighted numerators. -/
theorem MeromorphicFamily.weighted_num_eq_of_den_smul_eq
    (P Q R : MeromorphicFamily π π' θ θ') {α β : (ι → ℂ) → ℂ}
    (hα : Differentiable ℂ α) (hβ : Differentiable ℂ β)
    (h : ∀ t, R.den t • (α t • P.num t) = R.den t • (β t • Q.num t)) :
    ∀ t, α t • P.num t = β t • Q.num t := by
  refine P.weighted_num_eq_of_nonempty_open Q hα hβ
    (V := {t | R.den t ≠ 0}) (isOpen_ne_fun R.den_differentiable.continuous continuous_const)
    R.den_ne_zero ?_
  intro t ht
  exact smul_right_injective _ ht (h t)

private theorem den_smul_value (P : MeromorphicFamily π π' θ θ') {s : ι → ℂ}
    (hs : P.IsRegularAt s) : P.den s • P.value s = P.num s := by
  exact smul_inv_smul₀ hs _

end ChartComparison

variable [MeasurableSpace F] {σ : Equiv.Perm (Fin B.length)}

/-- Inversion differences with real part greater than `c` define a nonempty open set. -/
theorem inversionChamber_open_nonempty (c : ℝ) :
    let V : Set (Fin B.length → ℂ) :=
      {t | ∀ ij ∈ permutationInversions B.length σ, c < (t ij.1 - t ij.2).re}
    IsOpen V ∧ V.Nonempty := by
  dsimp only
  constructor
  · have he : {t : Fin B.length → ℂ |
        ∀ ij ∈ permutationInversions B.length σ, c < (t ij.1 - t ij.2).re} =
        ⋂ ij ∈ permutationInversions B.length σ,
          {t : Fin B.length → ℂ | c < (t ij.1 - t ij.2).re} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [he]
    exact isOpen_biInter_finset fun ij _ => isOpen_lt continuous_const
      (Complex.continuous_re.comp ((continuous_apply ij.1).sub (continuous_apply ij.2)))
  · let d : ℝ := max c 0 + 1
    have hd : 0 < d := by dsimp [d]; linarith [le_max_right c (0 : ℝ)]
    have hcd : c < d := by dsimp [d]; linarith [le_max_left c (0 : ℝ)]
    refine ⟨fun i => (-(d * (i.val : ℝ)) : ℝ), ?_⟩
    intro ij hij
    have hij' : ij.1.val + 1 ≤ ij.2.val :=
      ((mem_permutationInversions_iff _ _ _).mp hij).1
    have hgap : (ij.1.val : ℝ) + 1 ≤ (ij.2.val : ℝ) := by exact_mod_cast hij'
    have hm := mul_le_mul_of_nonneg_left hgap hd.le
    change c < (Complex.ofReal (-(d * (ij.1.val : ℝ))) -
      Complex.ofReal (-(d * (ij.2.val : ℝ)))).re
    simp only [Complex.sub_re, Complex.ofReal_re]
    nlinarith only [hcd, hm]

/-- Two presentations of the integral with the same Haar measure agree with denominators
cleared at all parameters. -/
theorem unnormalizedPresentations_cleared_eq {μ : AdditiveHaarMeasure F}
    {P Q : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hP : IsUnnormalizedPresentation μ σ π P) (hQ : IsUnnormalizedPresentation μ σ π Q) :
    ∀ s, Q.den s • P.num s = P.den s • Q.num s := by
  obtain ⟨cP, hP⟩ := hP
  obtain ⟨cQ, hQ⟩ := hQ
  obtain ⟨hopen, hne⟩ := inversionChamber_open_nonempty (σ := σ) (max cP cQ)
  refine P.weighted_num_eq_of_nonempty_open Q Q.den_differentiable P.den_differentiable
    hopen hne ?_
  intro t ht
  obtain ⟨hPt, hPInt⟩ := hP t (fun ij hij => (le_max_left cP cQ).trans_lt (ht ij hij))
  obtain ⟨hQt, hQInt⟩ := hQ t (fun ij hij => (le_max_right cP cQ).trans_lt (ht ij hij))
  have he : P.value t = Q.value t := by
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext g
    exact (hPInt f g).2.symm.trans (hQInt f g).2
  rw [← den_smul_value P hPt, ← den_smul_value Q hQt, he, smul_comm]

variable {S : ParameterSystem F} {a : Fˣ}

/-- The cleared normalization identity can use any unnormalized presentation for the same
Haar measure. The original witness's denominator can vanish at the parameter of interest. -/
theorem normalization_cleared_eq_of_unnormalized
    {P U₀ U : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {ds : Fin B.length → List S.Param}
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hU₀ : IsUnnormalizedPresentation (S.selfDualMeasure a) σ π U₀)
    (hU : IsUnnormalizedPresentation (S.selfDualMeasure a) σ π U)
    (h : ∀ t, (normalizingNumerator S σ ds t * U₀.den t) • P.num t =
      (P.den t * normalizingDenominator S σ ds a t) • U₀.num t) :
    ∀ t, (normalizingNumerator S σ ds t * U.den t) • P.num t =
      (P.den t * normalizingDenominator S σ ds a t) • U.num t := by
  apply P.weighted_num_eq_of_den_smul_eq U U₀
    ((normalizingNumerator_differentiable σ ds).mul U.den_differentiable)
    (P.den_differentiable.mul (normalizingDenominator_differentiable σ ds a hε))
  intro t
  calc
    U₀.den t • ((normalizingNumerator S σ ds t * U.den t) • P.num t) =
        U.den t • ((normalizingNumerator S σ ds t * U₀.den t) • P.num t) := by
      simp only [smul_smul]
      congr 1
      ring
    _ = U.den t • ((P.den t * normalizingDenominator S σ ds a t) • U₀.num t) := by rw [h t]
    _ = (P.den t * normalizingDenominator S σ ds a t) • (U.den t • U₀.num t) := smul_comm _ _ _
    _ = (P.den t * normalizingDenominator S σ ds a t) • (U₀.den t • U.num t) := by
      rw [unnormalizedPresentations_cleared_eq hU₀ hU t]
    _ = U₀.den t • ((P.den t * normalizingDenominator S σ ds a t) • U.num t) := smul_comm _ _ _

private theorem normalized_value_ne_zero_of_unnormalized
    {P U₀ U : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {ds : Fin B.length → List S.Param} {s : Fin B.length → ℂ}
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hU₀ : IsUnnormalizedPresentation (S.selfDualMeasure a) σ π U₀)
    (hU : IsUnnormalizedPresentation (S.selfDualMeasure a) σ π U)
    (h : ∀ t, (normalizingNumerator S σ ds t * U₀.den t) • P.num t =
      (P.den t * normalizingDenominator S σ ds a t) • U₀.num t)
    (hPs : P.IsRegularAt s) (hUs : U.IsRegularAt s) (hne : U.value s ≠ 0)
    (hden : normalizingDenominator S σ ds a s ≠ 0) : P.value s ≠ 0 := by
  intro hz
  have he := normalization_cleared_eq_of_unnormalized hε hU₀ hU h s
  simp only [← den_smul_value P hPs, hz, smul_zero,
    ← den_smul_value U hUs, smul_smul] at he
  exact (smul_ne_zero (mul_ne_zero (mul_ne_zero hPs hden) hUs) hne) he.symm

/-- A regular nonzero unnormalized value gives nonvanishing of every regular normalized
value when the normalizing denominator is nonzero for the block parameters. -/
theorem normalizedValue_ne_zero_of_unnormalized {s : Fin B.length → ℂ}
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hden : ∀ ds, IsBlockParameters S π ds → normalizingDenominator S σ ds a s ≠ 0)
    {U : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hU : IsUnnormalizedPresentation (S.selfDualMeasure a) σ π U)
    (hUs : U.IsRegularAt s) (hne : U.value s ≠ 0)
    (A) (hA : IsNormalizedValue S a σ π s A) : A ≠ 0 := by
  obtain ⟨P, ⟨ds, U₀, hds, hU₀, h⟩, hPs, rfl⟩ := hA
  exact normalized_value_ne_zero_of_unnormalized hε hU₀ hU h hPs hUs hne (hden ds hds)

/-- On the strict inversion cone each tempered block family admits a regular unnormalized
presentation with nonzero value. -/
def TemperedStrictUnnormalizedNonvanishing (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (π i)) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ, 0 < (s ij.1 - s ij.2).re) →
        ∃ U, IsUnnormalizedPresentation (S.selfDualMeasure a) σ π U ∧
          U.IsRegularAt s ∧ U.value s ≠ 0

/-- For real tempered blocks, a regular nonzero unnormalized value on the strict inversion
cone implies nonvanishing of every regular normalized value there. -/
theorem realTemperedStrictNonvanishing_of_unnormalized
    (hU : TemperedStrictUnnormalizedNonvanishing realParameterSystem) :
    TemperedStrictNonvanishing realParameterSystem := by
  intro a N B π hπ σ s hs A hA
  obtain ⟨U, hU, hUs, hne⟩ := hU a N B π hπ σ s hs
  refine normalizedValue_ne_zero_of_unnormalized (realPairEpsilon_differentiable a) ?_ hU hUs hne A hA
  intro ds hds
  have htemp := realBlockParameters_tempered (fun i => (hπ i).1) (fun i => (hπ i).2) hds
  exact (realNormalizingFactors_ne_zero_of_tempered σ ds s htemp.2).2 hs a

/-- For complex tempered blocks, a regular nonzero unnormalized value on the strict
inversion cone implies nonvanishing of every regular normalized value there. -/
theorem complexTemperedStrictNonvanishing_of_unnormalized
    (hU : TemperedStrictUnnormalizedNonvanishing complexParameterSystem) :
    TemperedStrictNonvanishing complexParameterSystem := by
  intro a N B π hπ σ s hs A hA
  obtain ⟨U, hU, hUs, hne⟩ := hU a N B π hπ σ s hs
  refine normalizedValue_ne_zero_of_unnormalized (complexPairEpsilon_differentiable a)
    ?_ hU hUs hne A hA
  intro ds hds
  have htemp := complexBlockParameters_tempered (fun i => (hπ i).1) (fun i => (hπ i).2) hds
  exact (complexNormalizingFactors_ne_zero_of_tempered σ ds s htemp.2).2 hs a

end Langlands.NormalizedIntertwining.Archimedean
