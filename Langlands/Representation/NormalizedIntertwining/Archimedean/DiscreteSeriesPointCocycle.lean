import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointNormalizedComposition
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointRealDenominator
import Langlands.Representation.NormalizedIntertwining.Archimedean.IdentityPresentation

/-! # The discrete series cocycle from the adjacent inverse identity -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}
  {N : ℕ} {B : BlockShape N} {π : Blocks F B} {a : Fˣ}

/-- Every permutation of a tuple of discrete series blocks admits a normalized
meromorphic presentation. -/
def DiscreteSeriesNormalizedPresentationExistenceFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
    ∀ σ : Equiv.Perm (Fin B.length),
      ∃ P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
        IsNormalizedPresentation S a σ π P

/-- The length-additive composition of unnormalized integrals constructs a
presentation for every permutation from adjacent presentations. -/
private theorem discreteSeries_unnormalizedPresentation_exists [BorelSpace F]
    (hI : InducedDeepConeIntegrabilityFor F) (hAdj : DiscreteSeriesAdjacentRootPresentationFor F S)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x)
    (σ : Equiv.Perm (Fin B.length)) :
    ∃ U : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsUnnormalizedPresentation (S.selfDualMeasure a) σ π U := by
  generalize hk : permutationInversionCount B.length σ = k
  induction k using Nat.strong_induction_on generalizing B with
  | h k ih =>
    by_cases hσ : σ = 1
    · subst σ
      exact ⟨identityPresentation π, identityPresentation_isUnnormalized _ π⟩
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
    have hlt : permutationInversionCount B.length u < k := by omega
    obtain ⟨_, _, ⟨_, P, _, hP, _⟩, _, _⟩ := hAdj a N B π hπ i j hij.symm
    obtain ⟨Q, hQ⟩ := ih _ hlt (B := permutedShape B v) (π := permutedBlocks v π)
      (fun l => hπ (v⁻¹ l)) u rfl
    obtain ⟨t, hPt, hQt, hU⟩ :=
      exists_compPermuted_isUnnormalizedPresentation hI (fun l => (hπ l).1) hlen hP hQ
    exact huv ▸ ⟨P.compPermuted Q (fun l => (hπ (v⁻¹ l)).1.2) hPt hQt, hU⟩

theorem discreteSeries_normalizedPresentation_exists [BorelSpace F]
    (hI : InducedDeepConeIntegrabilityFor F) (hAdj : DiscreteSeriesAdjacentRootPresentationFor F S)
    (hDisc : ∀ x, S.IsDiscrete x → S.exponentRe x = 0)
    (hε : ∀ a xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hnum : ∀ {l : ℕ} (σ : Equiv.Perm (Fin l)) (ds : Fin l → List S.Param),
      (∀ i p, p ∈ ds i → S.exponentRe p = 0) → normalizingNumerator S σ ds 0 ≠ 0) :
    DiscreteSeriesNormalizedPresentationExistenceFor F S := by
  intro a N B π hπ σ
  have ht (i : Fin B.length) : IsTemperedBlock S (π i) := by
    obtain ⟨_, p, hp, hpDisc, _⟩ := (hπ i).2
    refine ⟨[p], hp, fun q hq => ?_⟩
    obtain rfl := List.mem_singleton.mp hq
    exact hDisc _ hpDisc
  obtain ⟨ds, hds, hz⟩ := exists_temperedBlockParameters S ht
  obtain ⟨U, hU⟩ := discreteSeries_unnormalizedPresentation_exists (a := a) hI hAdj hπ σ
  have hopen : IsOpen {t | normalizingNumerator S σ ds t ≠ 0} :=
    isOpen_ne_fun (normalizingNumerator_differentiable _ ds).continuous continuous_const
  have hdense := dense_ne_zero_of_differentiable U.den_differentiable U.den_ne_zero
  obtain ⟨t, hUt, hnt⟩ := hdense.exists_mem_open hopen ⟨0, hnum σ ds hz⟩
  have h : ∃ t, normalizingNumerator S σ ds t ≠ 0 ∧ U.IsRegularAt t := ⟨t, hnt, hUt⟩
  exact ⟨normalizePresentation U (hε a) h, normalizePresentation_isNormalized hds hU (hε a) h⟩

theorem discreteSeriesNormalizedPresentationExistence_real :
    DiscreteSeriesNormalizedPresentationExistenceFor ℝ realParameterSystem :=
  discreteSeries_normalizedPresentation_exists inducedDeepConeIntegrability.1
    discreteSeriesAdjacentRootPresentation_real (fun _ hx => hx.1) realPairEpsilon_differentiable
    (fun σ ds hz => (realNormalizingFactors_ne_zero_of_tempered σ ds 0 hz).1 (by simp))

theorem discreteSeriesNormalizedPresentationExistence_complex :
    DiscreteSeriesNormalizedPresentationExistenceFor ℂ complexParameterSystem :=
  discreteSeries_normalizedPresentation_exists inducedDeepConeIntegrability.2
    discreteSeriesAdjacentRootPresentation_complex (fun _ hx => hx) complexPairEpsilon_differentiable
    (fun σ ds hz => (complexNormalizingFactors_ne_zero_of_tempered σ ds 0 hz).1 (by simp))

section Composition

variable {σ τ ρ : Equiv.Perm (Fin B.length)}

/-- The composition equality for meromorphic presentations with all denominators cleared. -/
def MeromorphicFamily.ClearedPermutationComposition
    (P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (Q : MeromorphicFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) τ))
    (R : MeromorphicFamily π (permutedBlocks (τ * σ) π) id (permutedParameter (τ * σ))) : Prop :=
  ∀ t, R.den t • (Q.num (permutedParameter σ t)).val.comp (P.num t).val =
    (P.den t * Q.den (permutedParameter σ t)) • (R.num t).val

private theorem regularLocus_permuted {d : (Fin B.length → ℂ) → ℂ}
    (hd : Differentiable ℂ d) (hne : ∃ t, d t ≠ 0) (v : Equiv.Perm (Fin B.length)) :
    IsOpen {t | d (permutedParameter (B := B) v t) ≠ 0} ∧
      Dense {t | d (permutedParameter (B := B) v t) ≠ 0} := by
  have hθ : Differentiable ℂ (permutedParameter (B := B) v) :=
    differentiable_pi.2 fun i => differentiable_apply (v⁻¹ i)
  obtain ⟨t, ht⟩ := hne
  have hfix : permutedParameter (B := B) v (fun i => t (v i)) = t :=
    funext fun j => congrArg t (v.apply_symm_apply j)
  have h : ∃ u, d (permutedParameter (B := B) v u) ≠ 0 :=
    ⟨fun i => t (v i), hfix.symm ▸ ht⟩
  exact ⟨isOpen_ne_fun (hd.comp hθ).continuous continuous_const,
    dense_ne_zero_of_differentiable (hd.comp hθ) h⟩

private theorem openDense_inter {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U ∧ Dense U) (hV : IsOpen V ∧ Dense V) : IsOpen (U ∩ V) ∧ Dense (U ∩ V) :=
  ⟨hU.1.inter hV.1, hU.2.inter_of_isOpen_left hV.2 hU.1⟩

omit [MeasurableSpace F] in
private theorem openDense_den {ι : Type} [Fintype ι] {B₁ B₂ : BlockShape N}
    {π₁ : Blocks F B₁} {π₂ : Blocks F B₂}
    {L : (ι → ℂ) → Fin B₁.length → ℂ} {M : (ι → ℂ) → Fin B₂.length → ℂ}
    (P : MeromorphicFamily π₁ π₂ L M) : IsOpen {t | P.den t ≠ 0} ∧ Dense {t | P.den t ≠ 0} :=
  ⟨isOpen_ne_fun P.den_differentiable.continuous continuous_const,
    dense_ne_zero_of_differentiable P.den_differentiable P.den_ne_zero⟩

omit [MeasurableSpace F] in
private theorem values_comp_of_clearedComposition
    {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {Q : MeromorphicFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) τ)}
    {R : MeromorphicFamily π (permutedBlocks (τ * σ) π) id (permutedParameter (τ * σ))}
    (h : P.ClearedPermutationComposition Q R) {t : Fin B.length → ℂ}
    (hP : P.IsRegularAt t) (hQ : Q.IsRegularAt (permutedParameter σ t)) (hR : R.IsRegularAt t) :
    (Q.value (permutedParameter σ t)).val.comp (P.value t).val = (R.value t).val := by
  change ((Q.den (permutedParameter σ t))⁻¹ • (Q.num (permutedParameter σ t)).val).comp
    ((P.den t)⁻¹ • (P.num t).val) = (R.den t)⁻¹ • (R.num t).val
  rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
  exact smul_eq_of_cocycle hR hP hQ (h t)

omit [MeasurableSpace F] in
private theorem clearedComposition_of_values_on_open
    (P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (Q : MeromorphicFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) τ))
    (R : MeromorphicFamily π (permutedBlocks (τ * σ) π) id (permutedParameter (τ * σ)))
    (hadm : ∀ i, IsAdmissibleGKModule ((permutedBlocks σ π) i).gkRep)
    {U : Set (Fin B.length → ℂ)} (hopen : IsOpen U) (hne : U.Nonempty)
    (h : ∀ t ∈ U, P.IsRegularAt t ∧ Q.IsRegularAt (permutedParameter σ t) ∧ R.IsRegularAt t ∧
      (Q.value (permutedParameter σ t)).val.comp (P.value t).val = (R.value t).val) :
    P.ClearedPermutationComposition Q R := by
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨hP₀, hQ₀, _, _⟩ := h t₀ ht₀
  let T := P.compPermuted Q hadm hP₀ hQ₀
  have heq : ∀ t, R.den t • T.num t = T.den t • R.num t := by
    refine T.weighted_num_eq_of_nonempty_open R R.den_differentiable T.den_differentiable
      hopen ⟨t₀, ht₀⟩ fun t ht => ?_
    obtain ⟨hP, hQ, hR, hv⟩ := h t ht
    have hT : T.IsRegularAt t := mul_ne_zero hP hQ
    have hval : T.value t = R.value t := by
      apply Subtype.ext
      exact (congrArg Subtype.val (P.compPermuted_value Q hadm hP₀ hQ₀ t)).trans hv
    have hTnum : T.den t • T.value t = T.num t := by
      rw [MeromorphicFamily.value, smul_smul, mul_inv_cancel₀ hT, one_smul]
    have hRnum : R.den t • R.value t = R.num t := by
      rw [MeromorphicFamily.value, smul_smul, mul_inv_cancel₀ hR, one_smul]
    rw [← hTnum, ← hRnum, hval, smul_smul, smul_smul, mul_comm]
  exact fun t => congrArg Subtype.val (heq t)

/-- The normalized cocycle identity for one pair of permutations and fixed inducing blocks. -/
def NormalizedCocycleAt (S : ParameterSystem F) (a : Fˣ)
    (σ τ : Equiv.Perm (Fin B.length)) (π : Blocks F B) : Prop :=
  ∀ (P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (Q : MeromorphicFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) τ))
    (R : MeromorphicFamily π (permutedBlocks (τ * σ) π) id (permutedParameter (τ * σ))),
    IsNormalizedPresentation S a σ π P →
    IsNormalizedPresentation S a (B := permutedShape B σ) τ (permutedBlocks σ π) Q →
    IsNormalizedPresentation S a (τ * σ) π R →
    P.ClearedPermutationComposition Q R

end Composition

/-- The inverse relation for adjacent normalized intertwining operators on discrete series. -/
def DiscreteSeriesAdjacentInverseFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
    ∀ (i j : Fin B.length), i.val + 1 = j.val →
      NormalizedCocycleAt S a (Equiv.swap i j) (Equiv.swap i j) π

/-- The normalized cocycle on tuples of irreducible admissible discrete series blocks. -/
def DiscreteSeriesNormalizedCocycleFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
    ∀ (σ τ : Equiv.Perm (Fin B.length)), NormalizedCocycleAt S a σ τ π

section Associativity

variable {σ τ ρ : Equiv.Perm (Fin B.length)}
  (hex : DiscreteSeriesNormalizedPresentationExistenceFor F S)
  (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x)

include hex hπ

set_option maxHeartbeats 2400000 in
private theorem normalizedCocycleAt_assoc_right
    (hστ : NormalizedCocycleAt S a σ τ π)
    (hτρ : NormalizedCocycleAt S a (B := permutedShape B σ) τ ρ (permutedBlocks σ π))
    (hσ_ρτ : NormalizedCocycleAt S a σ (ρ * τ) π) :
    NormalizedCocycleAt S a (τ * σ) ρ π := by
  intro D C G hD hC hG
  have hσπ (i : Fin (permutedShape B σ).length) := hπ (σ⁻¹ i)
  obtain ⟨A, hA⟩ := hex a N B π hπ σ
  obtain ⟨Q, hQ⟩ := hex a N (permutedShape B σ) (permutedBlocks σ π) hσπ τ
  obtain ⟨E, hE⟩ := hex a N (permutedShape B σ) (permutedBlocks σ π) hσπ (ρ * τ)
  have hU := openDense_inter (openDense_inter (openDense_den D)
    (regularLocus_permuted C.den_differentiable C.den_ne_zero (τ * σ)))
    (openDense_inter (openDense_den G) (openDense_inter (openDense_den A)
      (openDense_inter (regularLocus_permuted Q.den_differentiable Q.den_ne_zero σ)
        (regularLocus_permuted E.den_differentiable E.den_ne_zero σ))))
  refine clearedComposition_of_values_on_open D C G (fun i => (hπ ((τ * σ)⁻¹ i)).1.2)
    hU.1 hU.2.nonempty ?_
  rintro t ⟨⟨htD, htC⟩, htG, htA, htQ, htE⟩
  refine ⟨htD, htC, htG, ?_⟩
  have hvD := values_comp_of_clearedComposition (hστ A Q D hA hQ hD) htA htQ htD
  have hvE := values_comp_of_clearedComposition (hτρ Q C E hQ hC hE) htQ htC htE
  have hvG := values_comp_of_clearedComposition (hσ_ρτ A E G hA hE hG) htA htE htG
  calc
    _ = _ := congrArg (fun L => (C.value (permutedParameter (τ * σ) t)).val.comp L) hvD.symm
    _ = _ := congrArg (fun L => L.comp (A.value t).val) hvE
    _ = _ := hvG

set_option maxHeartbeats 2400000 in
private theorem normalizedCocycleAt_assoc_left
    (hστ : NormalizedCocycleAt S a σ τ π)
    (hτρ : NormalizedCocycleAt S a (B := permutedShape B σ) τ ρ (permutedBlocks σ π))
    (hτσ_ρ : NormalizedCocycleAt S a (τ * σ) ρ π) :
    NormalizedCocycleAt S a σ (ρ * τ) π := by
  intro A E G hA hE hG
  have hσπ (i : Fin (permutedShape B σ).length) := hπ (σ⁻¹ i)
  have hτσπ (i : Fin (permutedShape B (τ * σ)).length) := hπ ((τ * σ)⁻¹ i)
  obtain ⟨Q, hQ⟩ := hex a N (permutedShape B σ) (permutedBlocks σ π) hσπ τ
  obtain ⟨C, hC⟩ := hex a N (permutedShape B (τ * σ)) (permutedBlocks (τ * σ) π) hτσπ ρ
  obtain ⟨D, hD⟩ := hex a N B π hπ (τ * σ)
  have hU := openDense_inter (openDense_inter (openDense_den D)
    (regularLocus_permuted C.den_differentiable C.den_ne_zero (τ * σ)))
    (openDense_inter (openDense_den G) (openDense_inter (openDense_den A)
      (openDense_inter (regularLocus_permuted Q.den_differentiable Q.den_ne_zero σ)
        (regularLocus_permuted E.den_differentiable E.den_ne_zero σ))))
  refine clearedComposition_of_values_on_open A E G (fun i => (hσπ i).1.2)
    hU.1 hU.2.nonempty ?_
  rintro t ⟨⟨htD, htC⟩, htG, htA, htQ, htE⟩
  refine ⟨htA, htE, htG, ?_⟩
  have hvD := values_comp_of_clearedComposition (hστ A Q D hA hQ hD) htA htQ htD
  have hvE := values_comp_of_clearedComposition (hτρ Q C E hQ hC hE) htQ htC htE
  have hvG := values_comp_of_clearedComposition (hτσ_ρ D C G hD hC hG) htD htC htG
  calc
    _ = _ := congrArg (fun L => L.comp (A.value t).val) hvE.symm
    _ = _ := congrArg (fun L => (C.value (permutedParameter (τ * σ) t)).val.comp L) hvD
    _ = _ := hvG

end Associativity

private theorem length_mul_swap_of_ascent {i j : Fin B.length} {v : Equiv.Perm (Fin B.length)}
    (hij : i.val + 1 = j.val) (hasc : v i < v j) :
    permutationInversionCount B.length (v * Equiv.swap i j) =
      permutationInversionCount B.length v + permutationInversionCount B.length (Equiv.swap i j) := by
  have hd : (v * Equiv.swap i j) j < (v * Equiv.swap i j) i := by
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] using hasc
  have h := permutationInversionCount_mul_simpleReflection hij hd
  rw [show permutationInversionCount B.length (Equiv.swap i j) = 1 from
    permutationInversionCount_simpleReflection hij]
  simpa [simpleReflection, mul_assoc] using h.symm

variable [BorelSpace F]

set_option maxHeartbeats 2400000 in
private theorem normalizedCocycleAt_swap
    (hex : DiscreteSeriesNormalizedPresentationExistenceFor F S)
    (hadd : LengthAdditiveDiscreteSeriesCocycleFor F S)
    (hinv : DiscreteSeriesAdjacentInverseFor F S)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x)
    {i j : Fin B.length} (hij : i.val + 1 = j.val) (v : Equiv.Perm (Fin B.length)) :
    NormalizedCocycleAt S a (Equiv.swap i j) v π := by
  let t := Equiv.swap i j
  have ht : t * t = 1 := by simp [t]
  have hne : i ≠ j := by
    intro he
    have := congrArg Fin.val he
    omega
  rcases lt_or_gt_of_ne (v.injective.ne hne) with hasc | hdesc
  · exact hadd a N B π hπ t v (length_mul_swap_of_ascent hij hasc)
  let u := v * t
  have hu : u * t = v := by simp [u, t, mul_assoc]
  have hlen : permutationInversionCount B.length (u * t) =
      permutationInversionCount B.length u + permutationInversionCount B.length t := by
    rw [hu, show permutationInversionCount B.length t = 1 from
      permutationInversionCount_simpleReflection hij]
    exact (permutationInversionCount_mul_simpleReflection hij hdesc).symm
  have hlen' : permutationInversionCount B.length (u * (t * t)) =
      permutationInversionCount B.length u + permutationInversionCount B.length (t * t) := by
    rw [ht, mul_one, permutationInversionCount_one, add_zero]
  have htt := hinv a N B π hπ i j hij
  have htu : NormalizedCocycleAt S a (B := permutedShape B t) t u (permutedBlocks t π) :=
    hadd a N (permutedShape B t) (permutedBlocks t π) (fun l => hπ (t⁻¹ l)) t u hlen
  have httu : NormalizedCocycleAt S a (t * t) u π := hadd a N B π hπ (t * t) u hlen'
  have h := normalizedCocycleAt_assoc_left hex hπ htt htu httu
  rwa [hu] at h

set_option maxHeartbeats 2400000 in
/-- Associativity, the length-additive composition law and the adjacent inverse
law give the normalized cocycle for arbitrary pairs of permutations. -/
theorem discreteSeriesNormalizedCocycle_of_adjacentInverse
    (hex : DiscreteSeriesNormalizedPresentationExistenceFor F S)
    (hadd : LengthAdditiveDiscreteSeriesCocycleFor F S)
    (hinv : DiscreteSeriesAdjacentInverseFor F S) : DiscreteSeriesNormalizedCocycleFor F S := by
  intro a N B π hπ σ τ
  generalize hk : permutationInversionCount B.length σ = k
  induction k using Nat.strong_induction_on generalizing B with
  | h k ih =>
    by_cases hσ : σ = 1
    · subst σ
      exact hadd a N B π hπ 1 τ (by rw [mul_one, permutationInversionCount_one, add_zero])
    obtain ⟨i, j, hij, hd⟩ := PositiveSpherical.exists_adjacent_descent hσ
    let t := Equiv.swap i j
    let u := σ * t
    have hu : u * t = σ := by simp [u, t, mul_assoc]
    have hdrop : permutationInversionCount B.length u + 1 = permutationInversionCount B.length σ :=
      permutationInversionCount_mul_simpleReflection hij.symm hd
    have hlt : permutationInversionCount B.length u < k := by omega
    have hlen : permutationInversionCount B.length (u * t) =
        permutationInversionCount B.length u + permutationInversionCount B.length t := by
      rw [hu, show permutationInversionCount B.length t = 1 from
        permutationInversionCount_simpleReflection hij.symm]
      exact hdrop.symm
    have h₁ : NormalizedCocycleAt S a t u π := hadd a N B π hπ t u hlen
    have h₂ : NormalizedCocycleAt S a (B := permutedShape B t) u τ (permutedBlocks t π) :=
      ih _ hlt (B := permutedShape B t) (π := permutedBlocks t π) (fun l => hπ (t⁻¹ l)) u τ rfl
    have h₃ : NormalizedCocycleAt S a t (τ * u) π :=
      normalizedCocycleAt_swap hex hadd hinv hπ hij.symm (τ * u)
    have h := normalizedCocycleAt_assoc_right hex hπ h₁ h₂ h₃
    rwa [hu] at h

/-- Over the real and complex fields, the adjacent inverse identity suffices
to obtain the normalized discrete series cocycle. -/
def DiscreteSeriesNormalizedCocycleReductionStatement : Prop :=
  (DiscreteSeriesAdjacentInverseFor ℝ realParameterSystem →
    DiscreteSeriesNormalizedCocycleFor ℝ realParameterSystem) ∧
  (DiscreteSeriesAdjacentInverseFor ℂ complexParameterSystem →
    DiscreteSeriesNormalizedCocycleFor ℂ complexParameterSystem)

theorem discreteSeriesNormalizedCocycleReduction :
    DiscreteSeriesNormalizedCocycleReductionStatement :=
  ⟨discreteSeriesNormalizedCocycle_of_adjacentInverse
      discreteSeriesNormalizedPresentationExistence_real lengthAdditiveDiscreteSeriesCocycle.1,
    discreteSeriesNormalizedCocycle_of_adjacentInverse
      discreteSeriesNormalizedPresentationExistence_complex lengthAdditiveDiscreteSeriesCocycle.2⟩

end Langlands.NormalizedIntertwining.Archimedean
