import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedHolomorphyAssembly
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviLanding
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedStrictTransfer

/-! Length-additive normalized holomorphy from composition of convergent presentations. -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear BlockShape Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)

set_option backward.isDefEq.respectTransparency false

section Composition

variable {F : Type} [RCLike F] [MeasurableSpace F] [BorelSpace F]
  {N : ℕ} {B : BlockShape N} {π : Blocks F B} {σ τ : Equiv.Perm (Fin B.length)}

local notation "P₁" => MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)
local notation "P₂" => MeromorphicFamily (permutedBlocks σ π)
  (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id (permutedParameter (B := permutedShape B σ) τ)
local notation "P₃" => MeromorphicFamily π (permutedBlocks (τ * σ) π) id (permutedParameter (τ * σ))

private theorem cone_factors (hlen : permutationInversionCount B.length (τ * σ) =
    permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    {c : ℝ} {s : Fin B.length → ℂ}
    (hs : ∀ ij ∈ permutationInversions B.length (τ * σ), c < (s ij.1 - s ij.2).re) :
    (∀ ij ∈ permutationInversions B.length σ, c < (s ij.1 - s ij.2).re) ∧
    ∀ ij ∈ permutationInversions B.length τ, c < (permutedParameter σ s ij.1 - permutedParameter σ s ij.2).re := by
  have h := (permutationInversions_mul_of_length_additive τ σ hlen).1
  constructor
  · intro ij hij
    exact hs ij (h.symm ▸ Finset.mem_union_left _ hij)
  · intro ij hij
    change c < (s (σ⁻¹ ij.1) - s (σ⁻¹ ij.2)).re
    apply hs (permutationOnPairs σ.symm ij)
    rw [h]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨ij, hij, rfl⟩)

private theorem exists_unnormalized_compPermuted (μ : AdditiveHaarMeasure F)
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    (U : P₁) (V : P₂) (W : P₃)
    (hadm : ∀ i, IsAdmissibleGKModule ((permutedBlocks σ π) i).gkRep)
    (hU : IsUnnormalizedPresentation μ σ π U)
    (hV : IsUnnormalizedPresentation (B := permutedShape B σ) μ τ (permutedBlocks σ π) V)
    (hW : IsUnnormalizedPresentation μ (τ * σ) π W) :
    ∃ (s : Fin B.length → ℂ) (hs₁ : U.IsRegularAt s) (hs₂ : V.IsRegularAt (permutedParameter σ s)),
      IsUnnormalizedPresentation μ (τ * σ) π (U.compPermuted V hadm hs₁ hs₂) := by
  obtain ⟨cU, hcU⟩ := hU
  obtain ⟨cV, hcV⟩ := hV
  obtain ⟨cW, hcW⟩ := hW
  let c := max (max cU cV) cW
  have hUright (s : Fin B.length → ℂ)
      (hs : ∀ ij ∈ permutationInversions B.length (τ * σ), c < (s ij.1 - s ij.2).re) :=
    hcU s (fun ij hij => ((le_max_left cU cV).trans (le_max_left _ _)).trans_lt
      ((cone_factors hlen hs).1 ij hij))
  have hVright (s : Fin B.length → ℂ)
      (hs : ∀ ij ∈ permutationInversions B.length (τ * σ), c < (s ij.1 - s ij.2).re) :=
    hcV (permutedParameter σ s) (fun ij hij => ((le_max_right cU cV).trans (le_max_left _ _)).trans_lt
      ((cone_factors hlen hs).2 ij hij))
  obtain ⟨s, hs⟩ := inversionCone_nonempty (τ * σ) c
  refine ⟨s, (hUright s hs).1, (hVright s hs).1, c, fun t ht => ?_⟩
  refine ⟨mul_ne_zero (hUright t ht).1 (hVright t ht).1, ?_⟩
  rw [MeromorphicFamily.compPermuted_value]
  have hWright := hcW t (fun ij hij => (le_max_right _ _).trans_lt (ht ij hij))
  exact (hUright t ht).2.compPermuted hlen (hVright t ht).2 (fun f g => (hWright.2 f g).1)

variable {S : ParameterSystem F} {a : Fˣ}

omit [BorelSpace F] in
private theorem normalizingNumerator_comp (ds : Fin B.length → List S.Param)
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ) (t : Fin B.length → ℂ) :
    normalizingNumerator S (τ * σ) ds t = normalizingNumerator S σ ds t *
      normalizingNumerator S τ (fun i => ds (σ⁻¹ i)) (permutedParameter σ t) := by
  unfold normalizingNumerator
  rw [prod_permutationInversions_mul_of_length_additive τ σ hlen]
  rfl

omit [BorelSpace F] in
private theorem normalizingDenominator_comp (ds : Fin B.length → List S.Param)
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ) (t : Fin B.length → ℂ) :
    normalizingDenominator S (τ * σ) ds a t = normalizingDenominator S σ ds a t *
      normalizingDenominator S τ (fun i => ds (σ⁻¹ i)) a (permutedParameter σ t) := by
  unfold normalizingDenominator
  rw [prod_permutationInversions_mul_of_length_additive τ σ hlen]
  rfl

omit [BorelSpace F] in
private theorem normalizingNumerator_eq_of_perm {m : ℕ} (u : Equiv.Perm (Fin m))
    (hL : ∀ {xs xs' ys ys' : List S.Param}, xs.Perm xs' → ys.Perm ys' → S.pairL xs ys = S.pairL xs' ys')
    {ds es : Fin m → List S.Param} (h : ∀ i, (ds i).Perm (es i)) (t : Fin m → ℂ) :
    normalizingNumerator S u ds t = normalizingNumerator S u es t := by
  apply Finset.prod_congr rfl
  intro ij _
  rw [hL (h ij.1) ((h ij.2).map S.dual)]

omit [BorelSpace F] in
private theorem normalizingDenominator_eq_of_perm {m : ℕ} (u : Equiv.Perm (Fin m))
    (hL : ∀ {xs xs' ys ys' : List S.Param}, xs.Perm xs' → ys.Perm ys' → S.pairL xs ys = S.pairL xs' ys')
    (hε : ∀ {xs xs' ys ys' : List S.Param}, xs.Perm xs' → ys.Perm ys' →
      ∀ z, S.pairEpsilon xs ys a z = S.pairEpsilon xs' ys' a z)
    {ds es : Fin m → List S.Param} (h : ∀ i, (ds i).Perm (es i)) (t : Fin m → ℂ) :
    normalizingDenominator S u ds a t = normalizingDenominator S u es a t := by
  apply Finset.prod_congr rfl
  intro ij _
  rw [hL (h ij.1) ((h ij.2).map S.dual), hε (h ij.1) ((h ij.2).map S.dual)]

set_option maxHeartbeats 1300000 in
/-- The composition of normalized presentations for a length-additive product is a normalized
presentation when the product integral has an unnormalized presentation. -/
theorem isNormalizedPresentation_compPermuted_of_lengthAdditive
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (hpar : ∀ (i : Fin B.length) {xs ys : List S.Param},
      S.IsParameter (π i) xs → S.IsParameter (π i) ys → xs.Perm ys)
    (hL : ∀ {xs xs' ys ys' : List S.Param}, xs.Perm xs' → ys.Perm ys' → S.pairL xs ys = S.pairL xs' ys')
    (hε : ∀ {xs xs' ys ys' : List S.Param}, xs.Perm xs' → ys.Perm ys' →
      ∀ z, S.pairEpsilon xs ys a z = S.pairEpsilon xs' ys' a z)
    (hW : ∃ W : P₃, IsUnnormalizedPresentation (S.selfDualMeasure a) (τ * σ) π W)
    {s : Fin B.length → ℂ} {P : P₁} {Q : P₂}
    (hP : IsNormalizedPresentation S a σ π P)
    (hQ : IsNormalizedPresentation S a (B := permutedShape B σ) τ (permutedBlocks σ π) Q)
    (hPs : P.IsRegularAt s) (hQs : Q.IsRegularAt (permutedParameter σ s)) :
    IsNormalizedPresentation S a (τ * σ) π
      (P.compPermuted Q (fun i => (hπ (σ⁻¹ i)).2) hPs hQs) := by
  obtain ⟨ds, U, hds, hU, hPU⟩ := hP
  obtain ⟨es, V, hes, hV, hQV⟩ := hQ
  obtain ⟨W, hW⟩ := hW
  let hadm (i : Fin (permutedShape B σ).length) := (hπ (σ⁻¹ i)).2
  obtain ⟨r, hrU, hrV, hUV⟩ := exists_unnormalized_compPermuted (S.selfDualMeasure a) hlen U V W hadm hU hV hW
  let ds' (i : Fin (permutedShape B σ).length) := ds (σ⁻¹ i)
  have hp (i : Fin (permutedShape B σ).length) : (es i).Perm (ds' i) :=
    hpar (σ⁻¹ i) (hes i) (hds (σ⁻¹ i))
  refine ⟨ds, U.compPermuted V hadm hrU hrV, hds, hUV, ?_⟩
  intro t
  let t' := permutedParameter σ t
  have hQV' := hQV t'
  rw [normalizingNumerator_eq_of_perm τ hL hp, normalizingDenominator_eq_of_perm τ hL hε hp] at hQV'
  have he := congrArg₂ (fun A C => C.val.comp A.val) (hPU t) hQV'
  apply Subtype.ext
  change (normalizingNumerator S (τ * σ) ds t * (U.den t * V.den t')) •
      (Q.num t').val.comp (P.num t).val =
    ((P.den t * Q.den t') * normalizingDenominator S (τ * σ) ds a t) •
      (V.num t').val.comp (U.num t).val
  change (((normalizingNumerator S τ ds' t' * V.den t') • (Q.num t').val).comp
    ((normalizingNumerator S σ ds t * U.den t) • (P.num t).val)) =
    (((Q.den t' * normalizingDenominator S τ ds' a t') • (V.num t').val).comp
      ((P.den t * normalizingDenominator S σ ds a t) • (U.num t).val)) at he
  rw [LinearMap.smul_comp, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.comp_smul,
    smul_smul, smul_smul] at he
  rw [normalizingNumerator_comp ds hlen, normalizingDenominator_comp ds hlen]
  let n₁ := normalizingNumerator S σ ds t
  let n₂ := normalizingNumerator S τ ds' t'
  let d₁ := normalizingDenominator S σ ds a t
  let d₂ := normalizingDenominator S τ ds' a t'
  change (n₁ * n₂ * (U.den t * V.den t')) • (Q.num t').val.comp (P.num t).val =
    (P.den t * Q.den t' * (d₁ * d₂)) • (V.num t').val.comp (U.num t).val
  rw [show n₁ * n₂ * (U.den t * V.den t') = n₂ * V.den t' * (n₁ * U.den t) by ring,
    show P.den t * Q.den t' * (d₁ * d₂) = Q.den t' * d₂ * (P.den t * d₁) by ring]
  exact he

/-- A length-additive composition of regular normalized presentations remains regular. -/
theorem normalizedHolomorphicAt_mul_of_lengthAdditive
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (hpar : ∀ (i : Fin B.length) {xs ys : List S.Param},
      S.IsParameter (π i) xs → S.IsParameter (π i) ys → xs.Perm ys)
    (hL : ∀ {xs xs' ys ys' : List S.Param}, xs.Perm xs' → ys.Perm ys' → S.pairL xs ys = S.pairL xs' ys')
    (hε : ∀ {xs xs' ys ys' : List S.Param}, xs.Perm xs' → ys.Perm ys' →
      ∀ z, S.pairEpsilon xs ys a z = S.pairEpsilon xs' ys' a z)
    (hW : ∃ W : P₃, IsUnnormalizedPresentation (S.selfDualMeasure a) (τ * σ) π W)
    {s : Fin B.length → ℂ}
    (hP : IsNormalizedHolomorphicAt S a σ π s)
    (hQ : IsNormalizedHolomorphicAt S a (B := permutedShape B σ) τ
      (permutedBlocks σ π) (permutedParameter σ s)) :
    IsNormalizedHolomorphicAt S a (τ * σ) π s := by
  obtain ⟨P, hP, hPs⟩ := hP
  obtain ⟨Q, hQ, hQs⟩ := hQ
  exact ⟨P.compPermuted Q (fun i => (hπ (σ⁻¹ i)).2) hPs hQs,
    isNormalizedPresentation_compPermuted_of_lengthAdditive hlen hπ hpar hL hε hW hP hQ hPs hQs,
    mul_ne_zero hPs hQs⟩

omit [BorelSpace F] in
/-- Two normalized presentations with compatible parameter lists have the same value wherever
both are regular and the scalar normalizing numerator is nonzero. -/
theorem normalizedValue_eq_of_normalizingNumerator_ne_zero
    (hpar : ∀ (i : Fin B.length) {xs ys : List S.Param},
      S.IsParameter (π i) xs → S.IsParameter (π i) ys → xs.Perm ys)
    (hL : ∀ {xs xs' ys ys' : List S.Param}, xs.Perm xs' → ys.Perm ys' → S.pairL xs ys = S.pairL xs' ys')
    (hε : ∀ {xs xs' ys ys' : List S.Param}, xs.Perm xs' → ys.Perm ys' →
      ∀ z, S.pairEpsilon xs ys a z = S.pairEpsilon xs' ys' a z)
    (hεent : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    {s : Fin B.length → ℂ} {A D : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hn : ∀ ds, IsBlockParameters S π ds → normalizingNumerator S σ ds s ≠ 0)
    (hA : IsNormalizedValue S a σ π s A) (hD : IsNormalizedValue S a σ π s D) : A = D := by
  obtain ⟨P, ⟨ds, U, hds, hU, hPU⟩, hPs, rfl⟩ := hA
  obtain ⟨Q, ⟨es, V, hes, hV, hQV⟩, hQs, rfl⟩ := hD
  have hp (i : Fin B.length) : (es i).Perm (ds i) := hpar i (hes i) (hds i)
  have hQU := normalization_cleared_eq_of_unnormalized hεent hV hU hQV
  have H (t : Fin B.length → ℂ) : (normalizingNumerator S σ ds t * U.den t) •
      (Q.den t • P.num t) = (normalizingNumerator S σ ds t * U.den t) •
      (P.den t • Q.num t) := by
    have h := hQU t
    rw [normalizingNumerator_eq_of_perm σ hL hp, normalizingDenominator_eq_of_perm σ hL hε hp] at h
    calc
      _ = Q.den t • ((normalizingNumerator S σ ds t * U.den t) • P.num t) := smul_comm _ _ _
      _ = Q.den t • ((P.den t * normalizingDenominator S σ ds a t) • U.num t) := by rw [hPU]
      _ = P.den t • ((Q.den t * normalizingDenominator S σ ds a t) • U.num t) := by
        simp only [smul_smul]
        congr 1
        ring
      _ = _ := by rw [← h, smul_comm]
  have hweighted := P.weighted_num_eq_of_den_smul_eq Q U
    ((normalizingNumerator_differentiable σ ds).mul Q.den_differentiable)
    ((normalizingNumerator_differentiable σ ds).mul P.den_differentiable)
    (fun t => by simpa only [Pi.mul_apply, smul_smul, mul_assoc, mul_comm, mul_left_comm] using H t) s
  have he := smul_right_injective _ (hn ds hds)
    (show normalizingNumerator S σ ds s • (Q.den s • P.num s) =
      normalizingNumerator S σ ds s • (P.den s • Q.num s) from by
        simpa only [Pi.mul_apply, smul_smul] using hweighted)
  apply smul_right_injective _ (mul_ne_zero hPs hQs)
  simpa only [MeromorphicFamily.value, mul_smul, smul_inv_smul₀ hPs, smul_inv_smul₀ hQs,
    smul_comm (P.den s) (Q.den s)] using he

/-- At regular points on a length-additive product, the normalized value of the product
is the composition of the two values if the scalar normalizing numerator is nonzero. -/
theorem normalizedValue_comp_of_lengthAdditive
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (hpar : ∀ (i : Fin B.length) {xs ys : List S.Param},
      S.IsParameter (π i) xs → S.IsParameter (π i) ys → xs.Perm ys)
    (hL : ∀ {xs xs' ys ys' : List S.Param}, xs.Perm xs' → ys.Perm ys' → S.pairL xs ys = S.pairL xs' ys')
    (hε : ∀ {xs xs' ys ys' : List S.Param}, xs.Perm xs' → ys.Perm ys' →
      ∀ z, S.pairEpsilon xs ys a z = S.pairEpsilon xs' ys' a z)
    (hεent : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    {s : Fin B.length → ℂ}
    (hn : ∀ ds, IsBlockParameters S π ds → normalizingNumerator S (τ * σ) ds s ≠ 0)
    {A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    {D : InducedMap (permutedBlocks σ π) (permutedParameter σ s)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π))
      (permutedParameter (B := permutedShape B σ) τ (permutedParameter σ s))}
    {E : InducedMap π s (permutedBlocks (τ * σ) π) (permutedParameter (τ * σ) s)}
    (hA : IsNormalizedValue S a σ π s A)
    (hD : IsNormalizedValue S a (B := permutedShape B σ) τ
      (permutedBlocks σ π) (permutedParameter σ s) D)
    (hE : IsNormalizedValue S a (τ * σ) π s E) : E.1 = D.1.comp A.1 := by
  have hW : ∃ W : P₃, IsUnnormalizedPresentation (S.selfDualMeasure a) (τ * σ) π W := by
    obtain ⟨_, ⟨_, W, _, hW, _⟩, _, _⟩ := hE
    exact ⟨W, hW⟩
  obtain ⟨P, hP, hPs, rfl⟩ := hA
  obtain ⟨Q, hQ, hQs, rfl⟩ := hD
  have hcomp := isNormalizedPresentation_compPermuted_of_lengthAdditive
    hlen hπ hpar hL hε hW hP hQ hPs hQs
  let R := P.compPermuted Q (fun i => (hπ (σ⁻¹ i)).2) hPs hQs
  have hR : IsNormalizedValue S a (τ * σ) π s (R.value s) :=
    ⟨R, hcomp, mul_ne_zero hPs hQs, rfl⟩
  have he := normalizedValue_eq_of_normalizingNumerator_ne_zero hpar hL hε hεent hn hE hR
  rw [he, MeromorphicFamily.compPermuted_value]
  rfl

end Composition

section Values

variable {F : Type} [RCLike F] [MeasurableSpace F]

/-- Composition of regular tempered values on the closed cone for length-additive products. -/
def TemperedLengthAdditiveValueComposition (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (π i)) →
    ∀ (σ τ : Equiv.Perm (Fin B.length)),
      permutationInversionCount B.length (τ * σ) =
        permutationInversionCount B.length τ + permutationInversionCount B.length σ →
      ∀ s : Fin B.length → ℂ,
        (∀ ij ∈ permutationInversions B.length (τ * σ), 0 ≤ (s ij.1 - s ij.2).re) →
        ∀ A D E, IsNormalizedValue S a σ π s A →
          IsNormalizedValue S a (B := permutedShape B σ) τ
            (permutedBlocks σ π) (permutedParameter σ s) D →
          IsNormalizedValue S a (τ * σ) π s E → E.1 = D.1.comp A.1

end Values

theorem realTemperedLengthAdditiveValueComposition :
    TemperedLengthAdditiveValueComposition realParameterSystem := by
  intro a N B π hπ σ τ hlen s hs A D E hA hD hE
  refine normalizedValue_comp_of_lengthAdditive hlen (fun i => (hπ i).1) ?_
    (fun hx hy => realPairLFactor_perm hx hy) (fun hx hy z => realPairEpsilon_perm hx hy a _ _ z)
    (realPairEpsilon_differentiable a) ?_ hA hD hE
  · intro i xs ys hx hy
    obtain ⟨ds, hd, ht⟩ := (hπ i).2
    exact (realLanglandsParameter_perm_of_tempered (hπ i).1 hd hx ht).symm.trans
      (realLanglandsParameter_perm_of_tempered (hπ i).1 hd hy ht)
  · intro ds hds
    have ht := realBlockParameters_tempered (fun i => (hπ i).1) (fun i => (hπ i).2) hds
    exact (realNormalizingFactors_ne_zero_of_tempered (τ * σ) ds s ht.2).1 hs

theorem complexTemperedLengthAdditiveValueComposition :
    TemperedLengthAdditiveValueComposition complexParameterSystem := by
  intro a N B π hπ σ τ hlen s hs A D E hA hD hE
  refine normalizedValue_comp_of_lengthAdditive hlen (fun i => (hπ i).1)
    (fun i => complexLanglandsParameter_perm (hπ i).1)
    (fun hx hy => complexPairLFactor_perm hx hy) (fun hx hy z => complexPairEpsilon_perm hx hy a _ _ z)
    (complexPairEpsilon_differentiable a) ?_ hA hD hE
  intro ds hds
  have ht := complexBlockParameters_tempered (fun i => (hπ i).1) (fun i => (hπ i).2) hds
  exact (complexNormalizingFactors_ne_zero_of_tempered (τ * σ) ds s ht.2).1 hs

/-- Closed-cone normalized holomorphy for real irreducible admissible discrete-series blocks. -/
def RealDiscreteSeriesClosedConeHolomorphy : Prop :=
  ∀ (a : ℝˣ) (N : ℕ) (B : BlockShape N) (π : Blocks ℝ B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock realParameterSystem (π i) t) →
      NormalizedHolomorphicOnReorderings realParameterSystem a π

/-- In a real tempered family the parameter lists are unique up to permutation, so the
cleared normalization factors multiply along a length-additive product. -/
theorem realTemperedHolomorphyOfLengthAdditiveProduct :
    TemperedHolomorphyOfLengthAdditiveProduct realParameterSystem := by
  intro a N B π hπ σ τ hlen s hP hQ
  apply normalizedHolomorphicAt_mul_of_lengthAdditive hlen (fun i => (hπ i).1) (s := s) _ _ _ _ hP hQ
  · intro i xs ys hx hy
    obtain ⟨ds, hd, ht⟩ := (hπ i).2
    exact (realLanglandsParameter_perm_of_tempered (hπ i).1 hd hx ht).symm.trans
      (realLanglandsParameter_perm_of_tempered (hπ i).1 hd hy ht)
  · exact fun hx hy => realPairLFactor_perm hx hy
  · exact fun hx hy z => realPairEpsilon_perm hx hy a _ _ z
  · exact realUnnormalizedPresentationExistence (realParameterSystem.selfDualMeasure a) N B π
      (fun i => (hπ i).1) (τ * σ)

/-- The actual real discrete-series adjacent theorems and length-additive products give
holomorphy for all permutations on the closed inversion cone. -/
theorem realDiscreteSeriesClosedConeHolomorphy : RealDiscreteSeriesClosedConeHolomorphy := by
  intro a N B π hπ
  have ht (i : Fin B.length) : IsTemperedBlock realParameterSystem (π i) := by
    obtain ⟨_, x, hpar, hdisc, _⟩ := (hπ i).2
    refine ⟨[x], hpar, ?_⟩
    intro y hy
    obtain rfl := List.mem_singleton.mp hy
    exact hdisc.1
  apply normalizedHolomorphicOnReorderings_of_adjacent ht
  · intro ρ i j hij s hs
    exact realDiscreteAdjacentHolomorphy_of_unnormalized realUnnormalizedPresentationExistence a N
      (permutedShape B ρ) (permutedBlocks ρ π) (fun i => hπ (ρ⁻¹ i)) i j hij s hs
  · intro ρ σ τ hlen s hP hQ
    exact realTemperedHolomorphyOfLengthAdditiveProduct a N (permutedShape B ρ)
      (permutedBlocks ρ π) (fun i => ⟨(hπ (ρ⁻¹ i)).1, ht (ρ⁻¹ i)⟩) σ τ hlen s hP hQ

/-- The length-additive composition preserves normalized holomorphy for complex singleton
blocks. The strict-cone principal-series presentation supplies the product integral. -/
theorem complexSingletonNormalizedHolomorphicAt_mul_of_lengthAdditive (a : ℂˣ)
    {n : ℕ} {π : Blocks ℂ (singletons n)}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) {σ τ : Equiv.Perm (Fin n)}
    (hlen : permutationInversionCount n (τ * σ) =
      permutationInversionCount n τ + permutationInversionCount n σ)
    {s : Fin n → ℂ}
    (hP : IsNormalizedHolomorphicAt complexParameterSystem a σ π s)
    (hQ : IsNormalizedHolomorphicAt complexParameterSystem a (B := permutedShape (singletons n) σ)
      τ (permutedBlocks σ π) (permutedParameter σ s)) :
    IsNormalizedHolomorphicAt complexParameterSystem a (τ * σ) π s := by
  have hW : ∃ W, IsUnnormalizedPresentation (complexParameterSystem.selfDualMeasure a) (τ * σ) π W := by
    choose d hmem hχ using fun i => exists_complexCharacterData_of_block (π i) (hπ i)
    obtain ⟨W, hW⟩ := exists_complex_singleton_strictConePresentation
      (complexParameterSystem.selfDualMeasure a) d (fun i => (hπ i).2) hχ hmem (τ * σ)
    exact ⟨W, hW.isUnnormalizedPresentation⟩
  exact normalizedHolomorphicAt_mul_of_lengthAdditive hlen hπ
    (fun i => complexLanglandsParameter_perm (hπ i)) (fun hx hy => complexPairLFactor_perm hx hy)
    (fun hx hy z => complexPairEpsilon_perm hx hy a _ _ z) hW hP hQ

/-- Every closed-cone normalized exchange of complex irreducible admissible discrete-series
blocks is holomorphic. -/
theorem complexDiscreteSeriesClosedConeHolomorphy (a : ℂˣ) (N : ℕ) (B : BlockShape N)
    (π : Blocks ℂ B)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock complexParameterSystem (π i) t) :
    NormalizedHolomorphicOnReorderings complexParameterSystem a π := by
  choose t x hpar hdisc _ using fun i => (hπ i).2
  have hB : B = singletons N := eq_singletons_of_size_one fun i => ((hpar i).1).symm
  subst B
  have ht (i : Fin N) : IsTemperedBlock complexParameterSystem (π i) := by
    refine ⟨[x i], hpar i, ?_⟩
    intro y hy
    obtain rfl := List.mem_singleton.mp hy
    exact hdisc i
  apply normalizedHolomorphicOnReorderings_of_adjacent ht
  · intro ρ i j hij s hs
    exact complexSingletonAdjacentHolomorphy a N (permutedBlocks ρ π)
      (fun i => ⟨(hπ (ρ⁻¹ i)).1, ht (ρ⁻¹ i)⟩) i j hij.symm s hs
  · intro ρ σ τ hlen s hP hQ
    exact complexSingletonNormalizedHolomorphicAt_mul_of_lengthAdditive a
      (π := (permutedBlocks ρ π : Blocks ℂ (singletons N)))
      (fun i => (hπ (ρ⁻¹ i)).1) hlen hP hQ

end Langlands.NormalizedIntertwining.Archimedean
