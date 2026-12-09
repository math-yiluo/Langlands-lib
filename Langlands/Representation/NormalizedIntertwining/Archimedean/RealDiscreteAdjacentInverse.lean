import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteRefinedSwapScalars
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealLeviPresentationSquare
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingletonNormalizedCocycle
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointNormalizedComposition

/-! # Descent of the opposite real discrete-series intertwiners -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.HarmonicAnalysis
  Langlands.LocalFactor.Archimedean Langlands.Analysis.SeveralComplex BlockShape MeasureTheory Set
open RealSwapRefinement

open private num_apply_eq_den_smul_value from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealLeviPresentationSquare
open private normalized_scale_of_cleared from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointNormalizedComposition
open private clearedComposition_of_values_on_open values_comp_of_clearedComposition
  openDense_den openDense_inter regularLocus_permuted from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCocycle

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private local instance (n : ℕ) : MeasurableSpace (unitaryCompact ℝ n) := borel _
private local instance (n : ℕ) : BorelSpace (unitaryCompact ℝ n) := ⟨rfl⟩

local notation "PS" => realParameterSystem
local notation "expOf" => realBlockComplexExponent

variable {n : ℕ} {B : BlockShape n} {π : Blocks ℝ B} {σ : Equiv.Perm (Fin B.length)}

private theorem value_quotient_square (χ : RealLeviCharacters B) (D : RealLeviDistributions B)
    {μ : AdditiveHaarMeasure ℝ}
    (hQ : IsLeviQuotient B π χ.fineBlocks D.words D.coeff D.measures)
    (hQ' : IsLeviQuotient (permutedShape B σ) (permutedBlocks σ π)
      (permutedBlocks (B := singletons n) (singletonPermutation B σ) χ.fineBlocks : Blocks ℝ (singletons n))
      (D.permute σ).words (D.permute σ).coeff (D.permute σ).measures)
    {X : MeromorphicFamily χ.fineBlocks (permutedBlocks (singletonPermutation B σ) χ.fineBlocks)
      id (permutedParameter (B := singletons n) (singletonPermutation B σ))}
    {U : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hX : IsUnnormalizedPresentation μ (singletonPermutation B σ) χ.fineBlocks X)
    (hU : IsUnnormalizedPresentation μ σ π U)
    {s : Fin B.length → ℂ} (htX : X.IsRegularAt (singletonParameter B s)) (htU : U.IsRegularAt s)
    (f : inducedKFinite χ.fineBlocks (singletonParameter B s)) :
    (U.value s).val (hQ.toLinearMap s _ rfl f) =
      hQ'.toLinearMap (permutedParameter σ s) _ (permutedParameter_singletonParameter B σ s)
        ((X.value (singletonParameter B s)).val f) := by
  have h := realUnnormalizedLeviQuotientSquare χ D σ μ hQ hQ' X U hX hU s f
  rw [num_apply_eq_den_smul_value X htX, num_apply_eq_den_smul_value U htU,
    map_smul, smul_smul, smul_smul, mul_comm (X.den _)] at h
  exact (smul_right_injective _ (mul_ne_zero htU htX) h).symm

private theorem value_eq_ratio_smul {a : ℝˣ} {d : Fin B.length → RealBlock}
    {P U : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (h : ∀ s, (normalizingNumerator PS σ (fun l => [d l]) s * U.den s) • P.num s =
      (P.den s * normalizingDenominator PS σ (fun l => [d l]) a s) • U.num s)
    {s : Fin B.length → ℂ} (hn : normalizingNumerator PS σ (fun l => [d l]) s ≠ 0)
    (hp : P.IsRegularAt s) (hu : U.IsRegularAt s) :
    (P.value s).val = normalizationRatio a σ d s • (U.value s).val := by
  have h₀ := normalized_scale_of_cleared (X := (P.num s).val) (Y := (U.num s).val) hn hu
    (congrArg Subtype.val (h s))
  rw [show (P.value s).val = (P.den s)⁻¹ • (P.num s).val from rfl, h₀, smul_smul,
    ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hp, one_mul, normalizationRatio, div_eq_mul_inv]
  rfl

private theorem paired_parameters (d : Fin B.length → RealBlock)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (hd : IsBlockParameters PS π (fun l => [d l]))
    {ds : Fin B.length → List RealBlock} (hds : IsBlockParameters PS π ds) :
    ds = fun l => [d l] := funext fun l =>
  List.perm_singleton.mp (realLanglandsParameter_perm_of_unique realLanglandsQuotientUnique
    (hπ l) (hds l) (hd l))

private theorem exists_discreteLeviQuotient (d : Fin B.length → RealBlock)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (hd : IsBlockParameters PS π (fun l => [d l])) :
    ∃ (χ : RealLeviCharacters B) (D : RealLeviDistributions B),
      (∀ i, χ.character i = realPositionCharacter ((realBlockCharacters (d i)).map RealBlock.character)) ∧
      IsCommonRealLeviQuotient χ D D
        (π := π) (δ := π) (fun i => LinearEquiv.refl ℂ (π i).KFinite) := by
  choose r W c ν hν hW hmaps hsurj using fun i => real_singleParameter_distributionQuotient (hπ i) (hd i)
  let χ : RealLeviCharacters B :=
    ⟨fun i => realPositionCharacter ((realBlockCharacters (d i)).map RealBlock.character),
     fun i => realPositionCharacter_map_character_isCharacter (realBlockCharacters (d i))⟩
  let D : RealLeviDistributions B := ⟨r, W, c, ν, hν, hW⟩
  refine ⟨χ, D, fun _ => rfl, fun i w => hmaps i w.val w.2, ?_, fun _ _ => rfl⟩
  intro i v
  obtain ⟨f, hf, he⟩ := hsurj i v.val v.2
  exact ⟨⟨f, hf⟩, he⟩

private theorem fine_parameters (χ : RealLeviCharacters B) (d : Fin B.length → RealBlock)
    (hlen : ∀ l, (realBlockCharacters (d l)).length = B.size l)
    (hχ : ∀ i, χ.character i = realPositionCharacter ((realBlockCharacters (d i)).map RealBlock.character)) :
    IsBlockParameters PS χ.fineBlocks (fun p => [.character (coordinateCharacter d hlen p)]) := by
  intro p
  apply isRealLanglandsParameter_singleton_of_mem
  rw [χ.fineBlocks_space]
  apply Submodule.subset_span
  refine Set.mem_singleton_iff.mpr (funext fun g => ?_)
  rw [hχ (B.indexEquiv.symm p).1]
  change _ = realPositionCharacter ((realBlockCharacters (d (B.indexEquiv.symm p).1)).map RealBlock.character)
    ((Fin.cast (hlen _).symm (B.indexEquiv.symm p).2 : Fin _) : ℕ) (Matrix.GeneralLinearGroup.det g)
  rw [realPositionCharacter_map_character_get]
  rfl

private theorem permute_reverse_transform (D : RealLeviDistributions B)
    (σ : Equiv.Perm (Fin B.length)) :
    ((D.permute σ).permute σ⁻¹).transform = D.transform := by
  have h (C : BlockShape n) (E : RealLeviDistributions C) (hC : C = B)
      (hr : HEq E.order D.order) (hW : HEq E.words D.words)
      (hc : HEq E.coeff D.coeff) (hν : HEq E.measures D.measures) : E.transform = D.transform := by
    subst C
    cases E
    cases D
    dsimp only at hr hW hc hν
    cases hr
    cases hW
    cases hc
    cases hν
    rfl
  have hidx (i : Fin B.length) : σ.symm ((σ⁻¹).symm i) = i := by
    change σ.symm (σ i) = i
    exact σ.symm_apply_apply i
  apply h _ _ (permutedShape_reverse B σ) <;>
    refine Function.hfunext rfl fun i j he => ?_ <;> cases he
  · exact heq_of_eq (congrArg D.order (hidx _))
  · exact congr_arg_heq D.words (hidx _)
  · exact congr_arg_heq D.coeff (hidx _)
  · exact congr_arg_heq D.measures (hidx _)

private theorem restricted_den_openDense (χ : RealLeviCharacters B) {μ : AdditiveHaarMeasure ℝ}
    {X : MeromorphicFamily χ.fineBlocks (permutedBlocks (singletonPermutation B σ) χ.fineBlocks)
      id (permutedParameter (B := singletons n) (singletonPermutation B σ))}
    (hX : IsUnnormalizedPresentation μ (singletonPermutation B σ) χ.fineBlocks X) :
    IsOpen {s | X.den (singletonParameter B s) ≠ 0} ∧
      Dense {s | X.den (singletonParameter B s) ≠ 0} := by
  have hdiff : Differentiable ℂ (fun s => X.den (singletonParameter B s)) :=
    X.den_differentiable.comp (differentiable_pi.2 fun p => differentiable_apply (B.coordinateBlock p))
  obtain ⟨c, hc⟩ := id hX
  obtain ⟨s, hs⟩ := inversionCone_nonempty σ c
  exact ⟨isOpen_ne_fun hdiff.continuous continuous_const, dense_ne_zero_of_differentiable hdiff
    ⟨s, (hc _ (singletonParameter_cone B σ hs)).1⟩⟩

private theorem value_identity_apply {v : Equiv.Perm (Fin B.length)} (hv : v = 1) (a : ℝˣ)
    {R : MeromorphicFamily π (permutedBlocks v π) id (permutedParameter v)}
    (hR : IsNormalizedPresentation PS a v π R)
    {s : Fin B.length → ℂ} (hRs : R.IsRegularAt s) (f : inducedKFinite π s) :
    ((R.value s).val f).val = f.val := by
  subst v
  have hval : IsNormalizedValue PS a 1 π s (R.value s) := ⟨R, hR, hRs, rfl⟩
  rw [normalizedValue_one PS a hval]
  rfl

set_option maxHeartbeats 2800000 in
private theorem fine_opposite_value {η ξ : Blocks ℝ (singletons n)}
    (hη : ∀ p, (η p).IsIrreducibleAdmissible) {ρ κ : Equiv.Perm (Fin n)}
    (hκ : κ = ρ⁻¹) (hξ : ξ = permutedBlocks (B := singletons n) ρ η)
    (a : ℝˣ) (e : Fin n → RealBlock)
    (he : IsBlockParameters PS η (fun p => [e p]))
    (he' : IsBlockParameters PS ξ (fun p => [e (ρ⁻¹ p)]))
    {X : MeromorphicFamily (B := singletons n) η (permutedBlocks ρ η) id
      (permutedParameter (B := singletons n) ρ)}
    {Y : MeromorphicFamily (B := singletons n) ξ (permutedBlocks κ ξ) id
      (permutedParameter (B := singletons n) κ)}
    (hX : IsUnnormalizedPresentation (realParameterSystem.selfDualMeasure a) ρ η X)
    (hY : IsUnnormalizedPresentation (realParameterSystem.selfDualMeasure a) κ ξ Y)
    {t t' : Fin n → ℂ} (ht' : t' = permutedParameter (B := singletons n) ρ t)
    (hXt : X.IsRegularAt t) (hYt : Y.IsRegularAt t')
    (hn : normalizingNumerator PS ρ (fun p => [e p]) t ≠ 0)
    (hn' : normalizingNumerator PS κ (fun p => [e (ρ⁻¹ p)]) t' ≠ 0)
    (f : inducedKFinite η t) (z : inducedKFinite ξ t') (hz : z.val = ((X.value t).val f).val) :
    (normalizationRatio a ρ e t * normalizationRatio a κ (fun p => e (ρ⁻¹ p)) t') •
        ((Y.value t').val z).val = f.val := by
  subst κ ξ t'
  let t' := permutedParameter (B := singletons n) ρ t
  have hz' : z = (X.value t).val f := Subtype.ext hz
  subst z
  let P := normalizePresentation (S := PS) (a := a) (ds := fun p => [e p]) X
    (realPairEpsilon_differentiable a) ⟨t, hn, hXt⟩
  let Q := normalizePresentation (S := PS) (a := a) (ds := fun p => [e (ρ⁻¹ p)]) Y
    (realPairEpsilon_differentiable a) ⟨t', hn', hYt⟩
  have hP : IsNormalizedPresentation PS a ρ η P := normalizePresentation_isNormalized he hX _ _
  have hQ : IsNormalizedPresentation PS a ρ⁻¹ (permutedBlocks ρ η) Q :=
    normalizePresentation_isNormalized he' hY _ _
  have hregP : P.IsRegularAt t := mul_ne_zero hn hXt
  have hregQ : Q.IsRegularAt t' := mul_ne_zero hn' hYt
  have hm : ρ⁻¹ * ρ = 1 := inv_mul_cancel _
  have hR : IsNormalizedHolomorphicAt PS a (ρ⁻¹ * ρ) η t := by
    rw [hm]
    exact normalizedHolomorphicAt_one PS a η t he
  obtain ⟨R, hR, hregR⟩ := hR
  have hcomp := values_comp_of_clearedComposition
    (realSingletonNormalizedCocycle a n η hη ρ ρ⁻¹ P Q R hP hQ hR) hregP hregQ hregR
  have heval := (congrArg Subtype.val (LinearMap.congr_fun hcomp f)).trans
    (value_identity_apply hm a hR hregR f)
  have hpv : (P.value t).val = normalizationRatio a ρ e t • (X.value t).val := by
    have h := normalizePresentation_value (S := PS) (a := a) (ds := fun p => [e p])
      X (realPairEpsilon_differentiable a) ⟨t, hn, hXt⟩ t
    change (P.value t).val = (normalizationRatio a ρ e t • X.value t).val
    rw [h, normalizationRatio, div_eq_mul_inv, mul_comm]
  have hqv : (Q.value t').val = normalizationRatio a ρ⁻¹ (fun p => e (ρ⁻¹ p)) t' •
      (Y.value t').val := by
    have h := normalizePresentation_value (S := PS) (a := a) (ds := fun p => [e (ρ⁻¹ p)])
      Y (realPairEpsilon_differentiable a) ⟨t', hn', hYt⟩ t'
    change (Q.value t').val = (normalizationRatio a ρ⁻¹ (fun p => e (ρ⁻¹ p)) t' • Y.value t').val
    rw [h, normalizationRatio, div_eq_mul_inv, mul_comm]
  change (((Q.value t').val) (((P.value t).val) f)).val = f.val at heval
  rw [hpv, hqv, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul, mul_comm] at heval
  exact heval

private theorem nonreal_inversions_opposite {m : ℕ} (d : Fin m → RealBlock)
    (σ : Equiv.Perm (Fin m)) (s : Fin m → ℂ)
    (h : ∀ p ∈ permutationInversions m σ, (difference (d p.1) (d p.2) (s p.1 - s p.2)).im ≠ 0) :
    ∀ q ∈ permutationInversions m σ⁻¹,
      (difference (d (σ⁻¹ q.1)) (d (σ⁻¹ q.2)) (s (σ⁻¹ q.1) - s (σ⁻¹ q.2))).im ≠ 0 := by
  intro q hq
  rw [mem_permutationInversions_iff] at hq
  have hp : (σ⁻¹ q.2, σ⁻¹ q.1) ∈ permutationInversions m σ :=
    (mem_permutationInversions_iff m σ _).mpr ⟨hq.2, by simpa using hq.1⟩
  have hneg : difference (d (σ⁻¹ q.1)) (d (σ⁻¹ q.2)) (s (σ⁻¹ q.1) - s (σ⁻¹ q.2)) =
      -difference (d (σ⁻¹ q.2)) (d (σ⁻¹ q.1)) (s (σ⁻¹ q.2) - s (σ⁻¹ q.1)) := by
    unfold difference
    ring
  rw [hneg, Complex.neg_im, neg_ne_zero]
  exact h _ hp

private theorem nonreal_inversions_open (d : Fin B.length → RealBlock)
    (σ : Equiv.Perm (Fin B.length)) :
    IsOpen {s : Fin B.length → ℂ | ∀ p ∈ permutationInversions B.length σ,
        (difference (d p.1) (d p.2) (s p.1 - s p.2)).im ≠ 0} := by
  simp only [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro p
  apply isOpen_iInter_of_finite
  intro hp
  exact isOpen_ne_fun
    (Complex.continuous_im.comp
      ((((continuous_apply p.1).sub (continuous_apply p.2)).add continuous_const).sub continuous_const))
    continuous_const

private theorem nonreal_inversions_nonempty (d : Fin B.length → RealBlock)
    (σ : Equiv.Perm (Fin B.length)) :
    {s : Fin B.length → ℂ | ∀ p ∈ permutationInversions B.length σ,
        (difference (d p.1) (d p.2) (s p.1 - s p.2)).im ≠ 0}.Nonempty := by
  refine ⟨fun i => (i.val : ℂ) * Complex.I - expOf (d i), fun p hp => ?_⟩
  have hlt := ((mem_permutationInversions_iff B.length σ p).mp hp).1
  have he : difference (d p.1) (d p.2)
      ((p.1.val : ℂ) * Complex.I - expOf (d p.1) - ((p.2.val : ℂ) * Complex.I - expOf (d p.2))) =
        ((p.1.val : ℂ) - (p.2.val : ℂ)) * Complex.I := by
    unfold difference
    ring
  rw [he]
  have hlt' : p.1.val < p.2.val := hlt
  simpa [Complex.mul_im, sub_ne_zero] using
    (show (p.1.val : ℝ) ≠ p.2.val by exact_mod_cast hlt'.ne)

set_option maxHeartbeats 6200000 in
private theorem discrete_opposite_cocycle (a : ℝˣ)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (d : Fin B.length → RealBlock)
    (hd : IsBlockParameters PS π (fun l => [d l]))
    (hdw : ∀ l x, d l = .induced x → 0 < x.weight) :
    NormalizedCocycleAt PS a σ σ⁻¹ π := by
  intro P Q R hP hQ hR
  let B' := permutedShape B σ
  let π' := permutedBlocks σ π
  let τ : Equiv.Perm (Fin B'.length) := σ⁻¹
  let θ := permutedParameter (B := B) σ
  let μ := realParameterSystem.selfDualMeasure a
  let d' : Fin B'.length → RealBlock := fun i => d (σ⁻¹ i)
  have hπ' : ∀ i, (π' i).IsIrreducibleAdmissible := fun i => hπ (σ⁻¹ i)
  have hd' : IsBlockParameters PS π' (fun l => [d' l]) := fun i => hd (σ⁻¹ i)
  obtain ⟨ds, U, hds, hU, hPU⟩ := hP
  obtain ⟨ds', V, hds', hV, hQV⟩ := hQ
  have hs₀ := paired_parameters d hπ hd hds
  have hs₁ := paired_parameters d' hπ' hd' hds'
  subst ds ds'
  let hlen : ∀ l, (realBlockCharacters (d l)).length = B.size l :=
    fun l => length_realBlockCharacters (hd l).1
  obtain ⟨χ, D, hχ, hL⟩ := exists_discreteLeviQuotient d hπ hd
  let χ' := χ.permute σ
  let D' := D.permute σ
  let hL' := hL.permute σ
  let ρ := singletonPermutation B σ
  let κ := singletonPermutation B' τ
  have hκ : κ = ρ⁻¹ := blockPermutation_permute_symm B σ⁻¹
  have hχr : (permutedBlocks ρ χ.fineBlocks : Blocks ℝ (singletons n)) = χ'.fineBlocks :=
    χ.permuted_fineBlocks σ
  have L' : IsLeviQuotient B' π' (permutedBlocks ρ χ.fineBlocks : Blocks ℝ (singletons n))
      D'.words D'.coeff D'.measures := hχr.symm ▸ hL'.left_quotient
  have L'' : IsLeviQuotient (permutedShape B' τ) (permutedBlocks τ π')
      (permutedBlocks κ χ'.fineBlocks : Blocks ℝ (singletons n))
      (D'.permute τ).words (D'.permute τ).coeff (D'.permute τ).measures := by
    rw [χ'.permuted_fineBlocks τ]
    exact (hL'.permute τ).left_quotient
  let e (p : Fin n) : RealBlock := .character (coordinateCharacter d hlen p)
  let e' (p : Fin n) : RealBlock := e (ρ⁻¹ p)
  have he : IsBlockParameters PS χ.fineBlocks (fun p => [e p]) := fine_parameters χ d hlen hχ
  have he' : IsBlockParameters PS χ'.fineBlocks (fun p => [e' p]) :=
    hχr ▸ (show IsBlockParameters PS (permutedBlocks ρ χ.fineBlocks) (fun p => [e' p]) from
      fun i => he (ρ⁻¹ i))
  obtain ⟨X, hX⟩ := realUnnormalizedPresentationExistence μ n (singletons n)
    χ.fineBlocks χ.fineBlocks_admissible ρ
  obtain ⟨Y, hY⟩ := realUnnormalizedPresentationExistence μ n (singletons n)
    χ'.fineBlocks χ'.fineBlocks_admissible κ
  have hdY : Differentiable ℂ (fun sp => Y.den (singletonParameter B' sp)) :=
    Y.den_differentiable.comp (differentiable_pi.2 fun p => differentiable_apply (B'.coordinateBlock p))
  have hYne : ∃ sp, Y.den (singletonParameter B' sp) ≠ 0 :=
    (restricted_den_openDense χ' hY).2.nonempty
  have hreg := openDense_inter (openDense_den P)
    (openDense_inter (regularLocus_permuted Q.den_differentiable Q.den_ne_zero σ)
    (openDense_inter (openDense_den R) (openDense_inter (openDense_den U)
    (openDense_inter (regularLocus_permuted V.den_differentiable V.den_ne_zero σ)
    (openDense_inter (restricted_den_openDense χ hX) (regularLocus_permuted hdY hYne σ))))))
  have hopen := nonreal_inversions_open d σ
  refine clearedComposition_of_values_on_open P Q R (fun i => (hπ' i).2)
    (hopen.inter hreg.1) (hreg.2.inter_open_nonempty _ hopen (nonreal_inversions_nonempty d σ)) ?_
  rintro s ⟨hs, ⟨hsP, hsQ, hsR, hsU, hsV, hsX, hsY⟩⟩
  let sp := θ s
  let t := singletonParameter B s
  let t' := singletonParameter B' sp
  have ht' : permutedParameter (B := singletons n) ρ t = t' :=
    permutedParameter_singletonParameter B σ s
  have hcs := (normalizingFactors_ne_zero_of_nonreal a σ d s hs).1
  have hcsp := (normalizingFactors_ne_zero_of_nonreal a τ d' sp
    (nonreal_inversions_opposite d σ s hs)).1
  have hfs : ∀ p ∈ permutationInversions n ρ,
      (difference (e p.1) (e p.2) (t p.1 - t p.2)).im ≠ 0 := by
    intro p hp
    exact (difference_refinement_im d hlen s p.1 p.2).trans_ne
      (hs _ (mem_permutationInversions_of_singletonPermutation B σ hp))
  have hfsp : ∀ p ∈ permutationInversions n κ,
      (difference (e' p.1) (e' p.2) (t' p.1 - t' p.2)).im ≠ 0 := by
    rw [hκ, ← ht']
    exact nonreal_inversions_opposite e ρ t hfs
  have hft := (normalizingFactors_ne_zero_of_nonreal a ρ e t hfs).1
  have hft' := (normalizingFactors_ne_zero_of_nonreal a κ e' t' hfsp).1
  refine ⟨hsP, hsQ, hsR, LinearMap.ext fun b => ?_⟩
  obtain ⟨f, rfl⟩ := hL.left_quotient.toLinearMap_surjective s t rfl b
  let z : inducedKFinite χ'.fineBlocks t' := ⟨((X.value t).val f).val, by
    rw [← hχr, ← ht']
    exact ((X.value t).val f).2⟩
  have hz₀ : (U.value s).val (hL.left_quotient.toLinearMap s t rfl f) =
      hL'.left_quotient.toLinearMap sp t' rfl z :=
    (value_quotient_square χ D hL.left_quotient L' hX hU hsX hsU f).trans (Subtype.ext rfl)
  let q₂ := L''.toLinearMap (permutedParameter (B := B') τ sp)
    (permutedParameter (B := singletons n) κ t') (permutedParameter_singletonParameter B' τ sp)
  have hz₁ : (V.value sp).val (hL'.left_quotient.toLinearMap sp t' rfl z) =
      q₂ ((Y.value t').val z) :=
    value_quotient_square χ' D' hL'.left_quotient L'' hY hV hsY hsV z
  have hsc :
      normalizationRatio a σ d s * normalizationRatio a τ d' sp =
        normalizationRatio a ρ e t * normalizationRatio a κ e' t' := by
    rw [hκ, ← ht']
    exact (normalizationRatio_refinement_opposite a σ d hlen hdw s hs).symm
  have hfine := fine_opposite_value χ.fineBlocks_admissible hκ hχr.symm a e he he'
    hX hY ht'.symm hsX hsY hft hft' f z rfl
  let b₀ := hL.left_quotient.toLinearMap s t rfl f
  have hcoarse :
      (Q.value sp).val ((P.value s).val b₀) =
        (normalizationRatio a σ d s * normalizationRatio a τ d' sp) •
          (V.value sp).val ((U.value s).val b₀) := by
    rw [value_eq_ratio_smul hPU hcs hsP hsU, value_eq_ratio_smul hQV hcsp hsQ hsV]
    change normalizationRatio a τ d' sp • (V.value sp).val
      (normalizationRatio a σ d s • (U.value s).val b₀) = _
    rw [map_smul, smul_smul, mul_comm (normalizationRatio a τ d' sp)]
  apply Subtype.ext
  change ((Q.value sp).val ((P.value s).val b₀)).val = ((R.value s).val b₀).val
  rw [hcoarse, hsc, hz₀, hz₁, ← q₂.map_smul]
  rw [value_identity_apply (inv_mul_cancel σ) a hR hsR]
  change ((D.permute σ).permute σ⁻¹).transform
      ((normalizationRatio a ρ e t * normalizationRatio a κ e' t') • ((Y.value t').val z).val) =
    D.transform f.val
  rw [permute_reverse_transform, hfine]

/-- Opposite adjacent normalized intertwiners satisfy the meromorphic inverse
identity for real discrete-series blocks. -/
def RealDiscreteSeriesAdjacentInverseStatement : Prop :=
  DiscreteSeriesAdjacentInverseFor ℝ PS

theorem realDiscreteSeriesAdjacentInverse : RealDiscreteSeriesAdjacentInverseStatement := by
  intro a n B π hπ i j _
  choose x d hd hdisc _ using fun l => (hπ l).2
  have hw (l : Fin B.length) (c : ComplexCharacterData) (hc : d l = .induced c) : 0 < c.weight := by
    have h := hdisc l
    change IsRealUnitaryDiscreteBlock (d l) at h
    rw [hc] at h
    exact h.2
  have h := discrete_opposite_cocycle (σ := Equiv.swap i j) a (fun l => (hπ l).1) d hd hw
  simpa only [Equiv.Perm.inv_def, Equiv.symm_swap] using h

/-- The meromorphic normalized composition identity for real discrete series. -/
def RealDiscreteSeriesNormalizedCocycleStatement : Prop :=
  DiscreteSeriesNormalizedCocycleFor ℝ PS

theorem realDiscreteSeriesNormalizedCocycle : RealDiscreteSeriesNormalizedCocycleStatement :=
  discreteSeriesNormalizedCocycleReduction.1 realDiscreteSeriesAdjacentInverse

end Langlands.NormalizedIntertwining.Archimedean
