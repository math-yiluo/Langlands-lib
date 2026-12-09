import Langlands.Representation.NormalizedIntertwining.Archimedean.RealRefinementScalars
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteAdjacentInverse
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntertwiningAtPointReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockParameterExistence
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentRealizationReductionProof
import Langlands.Representation.Archimedean.RealLanglandsQuotientUniqueProof

/-!
# The normalized cocycle over `ℝ` by descent from character blocks

Every irreducible admissible block of `GL_n(ℝ)` with Langlands parameter list `ds` is a
distributional quotient of the principal series of the ordered characters of `ds`. The Levi
quotient maps intertwine the unnormalized operators of the character blocks with those of the
given blocks; the normalizing scalars of the two differ, but at generic parameters the defects of
their cocycle relations agree. Descending the cocycle of the normalized operators of the
character blocks gives the cleared normalized cocycle over `ℝ` for arbitrary irreducible
admissible blocks. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.HarmonicAnalysis
  Langlands.LocalFactor.Archimedean BlockShape MeasureTheory
open RealSwapRefinement

open private value_quotient_square restricted_den_openDense from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteAdjacentInverse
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

/-! ## Combinatorics of refined permutations -/

private theorem blockPermutation_permute_mul' {n : ℕ} (B : BlockShape n)
    (e f : Equiv.Perm (Fin B.length)) :
    (B.permute e).blockPermutation f * B.blockPermutation e = B.blockPermutation (e * f) := by
  refine Equiv.ext fun p => ?_
  obtain ⟨⟨k, x⟩, rfl⟩ := B.indexEquiv.surjective p
  obtain ⟨j, rfl⟩ := (e * f).surjective k
  have h1 : B.blockPermutation e (B.index (e (f j)) x) = (B.permute e).index (f j) x :=
    BlockShape.blockPermutation_index B e (f j) x
  have h2 : (B.permute e).blockPermutation f ((B.permute e).index (f j) x) =
      ((B.permute e).permute f).index j x :=
    BlockShape.blockPermutation_index (B.permute e) f j x
  have h3 : B.blockPermutation (e * f) (B.index ((e * f) j) x) =
      (B.permute (e * f)).index j x :=
    BlockShape.blockPermutation_index B (e * f) j x
  change (B.permute e).blockPermutation f (B.blockPermutation e (B.index (e (f j)) x)) =
    B.blockPermutation (e * f) (B.index ((e * f) j) x)
  rw [h1, h2, h3]
  rfl

/-- The refinement of `σ' σ` is the product of the refinements of `σ'` (on the permuted shape)
and of `σ`. -/
private theorem singletonPermutation_mul' {N : ℕ} (B : BlockShape N)
    (σ σ' : Equiv.Perm (Fin B.length)) :
    singletonPermutation (permutedShape B σ) σ' * singletonPermutation B σ =
      singletonPermutation B (σ' * σ) := by
  change (B.permute σ⁻¹).blockPermutation σ'⁻¹ * B.blockPermutation σ⁻¹ =
    B.blockPermutation (σ' * σ)⁻¹
  rw [blockPermutation_permute_mul', mul_inv_rev]

variable {n : ℕ} {B : BlockShape n}

/-- The refinement character at the coordinate moved back by the refined permutation is the
refinement character of the permuted character lists. -/
theorem realRefinementCharacter_permute (σ : Equiv.Perm (Fin B.length))
    (cs : Fin B.length → List RealCharacterData) (hlen : ∀ k, (cs k).length = B.size k)
    (q : Fin n) :
    realRefinementCharacter cs hlen (B.indexEquiv.symm ((singletonPermutation B σ)⁻¹ q)).1
        (B.indexEquiv.symm ((singletonPermutation B σ)⁻¹ q)).2 =
      realRefinementCharacter (B := permutedShape B σ) (fun k => cs (σ⁻¹ k))
        (fun k => hlen (σ⁻¹ k)) ((permutedShape B σ).indexEquiv.symm q).1
        ((permutedShape B σ).indexEquiv.symm q).2 := by
  change realRefinementCharacter cs hlen
      (B.indexEquiv.symm ((B.blockPermutation σ⁻¹)⁻¹ q)).1
      (B.indexEquiv.symm ((B.blockPermutation σ⁻¹)⁻¹ q)).2 = _
  rw [indexEquiv_symm_blockPermutation_inv]
  rfl

/-! ## Generic parameters -/

/-- All effective differences of entries of two distinct blocks are nonreal. -/
private def NonrealDifferences {m : ℕ} (dss : Fin m → List RealBlock) (s : Fin m → ℂ) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ dss i, ∀ y ∈ dss j, (difference x y (s i - s j)).im ≠ 0

private theorem isOpen_nonrealDifferences {m : ℕ} (dss : Fin m → List RealBlock) :
    IsOpen {s | NonrealDifferences dss s} := by
  have h : {s | NonrealDifferences dss s} = ⋂ i, ⋂ j, ⋂ (_ : i ≠ j),
      ⋂ (k : Fin (dss i).length), ⋂ (l : Fin (dss j).length),
        {s : Fin m → ℂ | (difference (dss i)[k.1] (dss j)[l.1] (s i - s j)).im ≠ 0} := by
    ext s
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hs i j hij k l
      exact hs i j hij _ (List.getElem_mem k.2) _ (List.getElem_mem l.2)
    · intro hs i j hij x hx y hy
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hy
      exact hs i j hij ⟨k, hk⟩ ⟨l, hl⟩
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun k =>
      isOpen_iInter_of_finite fun l => ?_
  exact isOpen_ne_fun
    (Complex.continuous_im.comp
      ((((continuous_apply i).sub (continuous_apply j)).add continuous_const).sub continuous_const))
    continuous_const

private theorem nonrealDifferences_nonempty {m : ℕ} (dss : Fin m → List RealBlock) :
    {s | NonrealDifferences dss s}.Nonempty := by
  let c : ℝ := ∑ i, ((dss i).map fun x => |(realBlockComplexExponent x).im|).sum
  have hnn (i : Fin m) : ∀ y ∈ (dss i).map (fun x => |(realBlockComplexExponent x).im|), 0 ≤ y := by
    intro y hy
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
    exact abs_nonneg _
  have hc (i : Fin m) (x : RealBlock) (hx : x ∈ dss i) :
      |(realBlockComplexExponent x).im| ≤ c := by
    have h1 := List.single_le_sum (hnn i) _
      (List.mem_map_of_mem (f := fun x => |(realBlockComplexExponent x).im|) hx)
    have h2 : ((dss i).map fun x => |(realBlockComplexExponent x).im|).sum ≤ c :=
      Finset.single_le_sum (f := fun i => ((dss i).map fun x =>
        |(realBlockComplexExponent x).im|).sum) (fun i _ => List.sum_nonneg (hnn i))
        (Finset.mem_univ i)
    exact h1.trans h2
  refine ⟨fun i => ((i : ℕ) : ℂ) * ((2 * c + 1 : ℝ) : ℂ) * Complex.I, ?_⟩
  intro i j hij x hx y hy
  have hx' := abs_le.mp (hc i x hx)
  have hy' := abs_le.mp (hc j y hy)
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc i x hx)
  have him (k : Fin m) : (((k : ℕ) : ℂ) * ((2 * c + 1 : ℝ) : ℂ) * Complex.I).im =
      (k : ℕ) * (2 * c + 1) := by
    simp
  simp only [difference, Complex.add_im, Complex.sub_im, him]
  intro h
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hle : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hlt
    nlinarith
  · have hle : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hlt
    nlinarith

/-! ## Values of normalized presentations -/

variable {π : Blocks ℝ B} {σ : Equiv.Perm (Fin B.length)}

private theorem value_eq_listRatio_smul {a : ℝˣ} {ds : Fin B.length → List RealBlock}
    {P U : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (h : ∀ s, (normalizingNumerator PS σ ds s * U.den s) • P.num s =
      (P.den s * normalizingDenominator PS σ ds a s) • U.num s)
    {s : Fin B.length → ℂ} (hn : normalizingNumerator PS σ ds s ≠ 0)
    (hp : P.IsRegularAt s) (hu : U.IsRegularAt s) :
    (P.value s).val = (normalizingDenominator PS σ ds a s / normalizingNumerator PS σ ds s) •
      (U.value s).val := by
  have h₀ := normalized_scale_of_cleared (X := (P.num s).val) (Y := (U.num s).val) hn hu
    (congrArg Subtype.val (h s))
  rw [show (P.value s).val = (P.den s)⁻¹ • (P.num s).val from rfl, h₀, smul_smul,
    ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hp, one_mul, div_eq_mul_inv]
  rfl

private theorem fine_parameters_lists (χ : RealLeviCharacters B)
    (cs : Fin B.length → List RealCharacterData) (hlen : ∀ k, (cs k).length = B.size k)
    (hχ : ∀ i, χ.character i = realPositionCharacter ((cs i).map RealBlock.character)) :
    IsBlockParameters PS χ.fineBlocks (fun p => [RealBlock.character
      (realRefinementCharacter cs hlen (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2)]) := by
  intro p
  apply isRealLanglandsParameter_singleton_of_mem
  rw [χ.fineBlocks_space]
  apply Submodule.subset_span
  refine Set.mem_singleton_iff.mpr (funext fun g => ?_)
  rw [hχ (B.indexEquiv.symm p).1]
  change _ = realPositionCharacter ((cs (B.indexEquiv.symm p).1).map RealBlock.character)
    ((Fin.cast (hlen _).symm (B.indexEquiv.symm p).2 : Fin _) : ℕ)
      (Matrix.GeneralLinearGroup.det g)
  rw [realPositionCharacter_map_character_get]
  rfl

set_option maxHeartbeats 8000000 in
/-- The normalized cocycle of character blocks, written with the unnormalized values and the
normalizing scalars. -/
private theorem fine_composition_value {η ξ : Blocks ℝ (singletons n)}
    (hη : ∀ p, (η p).IsIrreducibleAdmissible) {ρ κ ρ₃ : Equiv.Perm (Fin n)}
    (hρ₃ : κ * ρ = ρ₃) (hξ : ξ = permutedBlocks (B := singletons n) ρ η)
    (a : ℝˣ) (e : Fin n → RealBlock)
    (he : IsBlockParameters PS η (fun p => [e p]))
    (he' : IsBlockParameters PS ξ (fun p => [e (ρ⁻¹ p)]))
    {X : MeromorphicFamily (B := singletons n) η (permutedBlocks ρ η) id
      (permutedParameter (B := singletons n) ρ)}
    {Y : MeromorphicFamily (B := singletons n) ξ (permutedBlocks κ ξ) id
      (permutedParameter (B := singletons n) κ)}
    {Z : MeromorphicFamily (B := singletons n) η (permutedBlocks ρ₃ η) id
      (permutedParameter (B := singletons n) ρ₃)}
    (hX : IsUnnormalizedPresentation (realParameterSystem.selfDualMeasure a) ρ η X)
    (hY : IsUnnormalizedPresentation (realParameterSystem.selfDualMeasure a) κ ξ Y)
    (hZ : IsUnnormalizedPresentation (realParameterSystem.selfDualMeasure a) ρ₃ η Z)
    {t t' : Fin n → ℂ} (ht' : t' = permutedParameter (B := singletons n) ρ t)
    (hXt : X.IsRegularAt t) (hYt : Y.IsRegularAt t') (hZt : Z.IsRegularAt t)
    (hn : normalizingNumerator PS ρ (fun p => [e p]) t ≠ 0)
    (hn' : normalizingNumerator PS κ (fun p => [e (ρ⁻¹ p)]) t' ≠ 0)
    (hn₃ : normalizingNumerator PS ρ₃ (fun p => [e p]) t ≠ 0)
    (f : inducedKFinite η t) (z : inducedKFinite ξ t') (hz : z.val = ((X.value t).val f).val) :
    (normalizationRatio a ρ e t * normalizationRatio a κ (fun p => e (ρ⁻¹ p)) t') •
        ((Y.value t').val z).val =
      normalizationRatio a ρ₃ e t • ((Z.value t).val f).val := by
  subst ξ t' ρ₃
  let t' := permutedParameter (B := singletons n) ρ t
  have hz' : z = (X.value t).val f := Subtype.ext hz
  subst z
  let P := normalizePresentation (S := PS) (a := a) (ds := fun p => [e p]) X
    (realPairEpsilon_differentiable a) ⟨t, hn, hXt⟩
  let Q := normalizePresentation (S := PS) (a := a) (ds := fun p => [e (ρ⁻¹ p)]) Y
    (realPairEpsilon_differentiable a) ⟨t', hn', hYt⟩
  let R := normalizePresentation (S := PS) (a := a) (ds := fun p => [e p]) Z
    (realPairEpsilon_differentiable a) ⟨t, hn₃, hZt⟩
  have hP : IsNormalizedPresentation PS a ρ η P := normalizePresentation_isNormalized he hX _ _
  have hQ : IsNormalizedPresentation PS a κ (permutedBlocks ρ η) Q :=
    normalizePresentation_isNormalized he' hY _ _
  have hR : IsNormalizedPresentation PS a (κ * ρ) η R :=
    normalizePresentation_isNormalized he hZ _ _
  have hregP : P.IsRegularAt t := mul_ne_zero hn hXt
  have hregQ : Q.IsRegularAt t' := mul_ne_zero hn' hYt
  have hregR : R.IsRegularAt t := mul_ne_zero hn₃ hZt
  have hcomp := values_comp_of_clearedComposition
    (realSingletonNormalizedCocycle a n η hη ρ κ P Q R hP hQ hR) hregP hregQ hregR
  have heval := congrArg Subtype.val (LinearMap.congr_fun hcomp f)
  have hpv : (P.value t).val = normalizationRatio a ρ e t • (X.value t).val := by
    have h := normalizePresentation_value (S := PS) (a := a) (ds := fun p => [e p])
      X (realPairEpsilon_differentiable a) ⟨t, hn, hXt⟩ t
    change (P.value t).val = (normalizationRatio a ρ e t • X.value t).val
    rw [h, normalizationRatio, div_eq_mul_inv, mul_comm]
  have hqv : (Q.value t').val = normalizationRatio a κ (fun p => e (ρ⁻¹ p)) t' •
      (Y.value t').val := by
    have h := normalizePresentation_value (S := PS) (a := a) (ds := fun p => [e (ρ⁻¹ p)])
      Y (realPairEpsilon_differentiable a) ⟨t', hn', hYt⟩ t'
    change (Q.value t').val = (normalizationRatio a κ (fun p => e (ρ⁻¹ p)) t' • Y.value t').val
    rw [h, normalizationRatio, div_eq_mul_inv, mul_comm]
  have hrv : (R.value t).val = normalizationRatio a (κ * ρ) e t • (Z.value t).val := by
    have h := normalizePresentation_value (S := PS) (a := a) (ds := fun p => [e p])
      Z (realPairEpsilon_differentiable a) ⟨t, hn₃, hZt⟩ t
    change (R.value t).val = (normalizationRatio a (κ * ρ) e t • Z.value t).val
    rw [h, normalizationRatio, div_eq_mul_inv, mul_comm]
  change (((Q.value t').val) (((P.value t).val) f)).val = ((R.value t).val f).val at heval
  rw [hpv, hqv, hrv, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
    smul_smul, mul_comm (normalizationRatio a κ _ _)] at heval
  exact heval

/-! ## The cocycle -/

private theorem nonrealDifferences_permuted {m : ℕ} {dss : Fin m → List RealBlock}
    {s : Fin m → ℂ} (h : NonrealDifferences dss s) (σ : Equiv.Perm (Fin m)) :
    NonrealDifferences (fun i => dss (σ⁻¹ i)) (fun i => s (σ⁻¹ i)) :=
  fun i j hij => h (σ⁻¹ i) (σ⁻¹ j) (fun he => hij (σ⁻¹.injective he))

private theorem nonrealDifferences_inversions {m : ℕ} {dss : Fin m → List RealBlock}
    {s : Fin m → ℂ} (h : NonrealDifferences dss s) (σ : Equiv.Perm (Fin m)) :
    ∀ ij ∈ permutationInversions m σ, ∀ x ∈ dss ij.1, ∀ y ∈ dss ij.2,
      (difference x y (s ij.1 - s ij.2)).im ≠ 0 := fun ij hij =>
  h ij.1 ij.2 ((mem_permutationInversions_iff m σ ij).mp hij).1.ne

/-- The cleared normalized cocycle for arbitrary irreducible admissible blocks of `GL_n(ℝ)`. -/
theorem realNormalizedCocycleAt (a : ℝˣ) (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (σ σ' : Equiv.Perm (Fin B.length)) : NormalizedCocycleAt PS a σ σ' π := by
  intro P Q R hP hQ hR
  let B' := permutedShape B σ
  let π' := permutedBlocks σ π
  let θ := permutedParameter (B := B) σ
  let μ := realParameterSystem.selfDualMeasure a
  obtain ⟨dss, hdss⟩ := exists_realBlockParameters hπ
  let dss' : Fin B'.length → List RealBlock := fun i => dss (σ⁻¹ i)
  have hdss' : IsBlockParameters PS π' dss' := fun i => hdss (σ⁻¹ i)
  have hπ' : ∀ i, (π' i).IsIrreducibleAdmissible := fun i => hπ (σ⁻¹ i)
  have hw : ∀ i, ∀ d, RealBlock.induced d ∈ dss i → 0 < d.weight := fun i => (hdss i).2.2.1
  have hL1 : ∀ xs xs' ys ys' : List RealBlock, xs.Perm xs' → ys.Perm ys' →
      realParameterSystem.pairL xs ys = realParameterSystem.pairL xs' ys' := fun _ _ _ _ hx hy => realPairLFactor_perm hx hy
  have hE1 : ∀ xs xs' ys ys' : List RealBlock, xs.Perm xs' → ys.Perm ys' →
      realParameterSystem.pairEpsilon xs ys = realParameterSystem.pairEpsilon xs' ys' := fun _ _ _ _ hx hy => by
    funext c z
    exact realPairEpsilon_perm hx hy _ _ _ _
  obtain ⟨ds, U, hds, hU, hPU⟩ := hP
  obtain ⟨ds', V, hds', hV, hQV⟩ := hQ
  obtain ⟨ds₃, W, hds₃, hW, hRW⟩ := hR
  have hp₁ : ∀ i, (ds i).Perm (dss i) := fun i =>
    realLanglandsParameter_perm_of_unique realLanglandsQuotientUnique (hπ i) (hds i) (hdss i)
  have hp₂ : ∀ i, (ds' i).Perm (dss' i) := fun i =>
    realLanglandsParameter_perm_of_unique realLanglandsQuotientUnique (hπ' i) (hds' i) (hdss' i)
  have hp₃ : ∀ i, (ds₃ i).Perm (dss i) := fun i =>
    realLanglandsParameter_perm_of_unique realLanglandsQuotientUnique (hπ i) (hds₃ i) (hdss i)
  rw [normalizingNumerator_congr_perm PS hL1 σ hp₁,
    normalizingDenominator_congr_perm PS hL1 hE1 σ hp₁ a] at hPU
  rw [normalizingNumerator_congr_perm PS hL1 σ' hp₂,
    normalizingDenominator_congr_perm PS hL1 hE1 σ' hp₂ a] at hQV
  rw [normalizingNumerator_congr_perm PS hL1 (σ' * σ) hp₃,
    normalizingDenominator_congr_perm PS hL1 hE1 (σ' * σ) hp₃ a] at hRW
  let cs : Fin B.length → List RealCharacterData := fun i => (dss i).flatMap realBlockCharacters
  have hlen : ∀ k, (cs k).length = B.size k := fun k =>
    length_flatMap_realBlockCharacters (dss k) (hdss k).1
  obtain ⟨χ, D, hχ, hL⟩ := exists_realParameterLeviQuotient hπ hdss
  let χ' := χ.permute σ
  let D' := D.permute σ
  let hL' := hL.permute σ
  let ρ := singletonPermutation B σ
  let κ := singletonPermutation B' σ'
  let ρ₃ := singletonPermutation B (σ' * σ)
  have hρ₃ : κ * ρ = ρ₃ := singletonPermutation_mul' B σ σ'
  have hχr : (permutedBlocks ρ χ.fineBlocks : Blocks ℝ (singletons n)) = χ'.fineBlocks :=
    χ.permuted_fineBlocks σ
  have L' : IsLeviQuotient B' π' (permutedBlocks ρ χ.fineBlocks : Blocks ℝ (singletons n))
      D'.words D'.coeff D'.measures := hχr.symm ▸ hL'.left_quotient
  have L'' : IsLeviQuotient (permutedShape B' σ') (permutedBlocks (B := B') σ' π')
      (permutedBlocks κ χ'.fineBlocks : Blocks ℝ (singletons n))
      (D'.permute σ').words (D'.permute σ').coeff (D'.permute σ').measures := by
    rw [χ'.permuted_fineBlocks σ']
    exact (hL'.permute σ').left_quotient
  have L₃ : IsLeviQuotient (permutedShape B (σ' * σ)) (permutedBlocks (σ' * σ) π)
      (permutedBlocks ρ₃ χ.fineBlocks : Blocks ℝ (singletons n))
      (D.permute (σ' * σ)).words (D.permute (σ' * σ)).coeff (D.permute (σ' * σ)).measures := by
    rw [χ.permuted_fineBlocks (σ' * σ)]
    exact (hL.permute (σ' * σ)).left_quotient
  let e (p : Fin n) : RealBlock :=
    .character (realRefinementCharacter cs hlen (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2)
  let e' (p : Fin n) : RealBlock := .character (realRefinementCharacter (B := B')
    (fun k => cs (σ⁻¹ k)) (fun k => hlen (σ⁻¹ k)) (B'.indexEquiv.symm p).1
      (B'.indexEquiv.symm p).2)
  have hee : (fun p => e (ρ⁻¹ p)) = e' := funext fun p =>
    congrArg RealBlock.character (realRefinementCharacter_permute σ cs hlen p)
  have hee' : (fun p => [e (ρ⁻¹ p)]) = fun p => [e' p] := funext fun p =>
    congrArg (fun c => [RealBlock.character c]) (realRefinementCharacter_permute σ cs hlen p)
  have he : IsBlockParameters PS χ.fineBlocks (fun p => [e p]) :=
    fine_parameters_lists χ cs hlen hχ
  have he' : IsBlockParameters PS χ'.fineBlocks (fun p => [e (ρ⁻¹ p)]) :=
    hχr ▸ (show IsBlockParameters PS (permutedBlocks ρ χ.fineBlocks) (fun p => [e (ρ⁻¹ p)]) from
      fun i => he (ρ⁻¹ i))
  obtain ⟨X, hX⟩ := realUnnormalizedPresentationExistence μ n (singletons n)
    χ.fineBlocks χ.fineBlocks_admissible ρ
  obtain ⟨Y, hY⟩ := realUnnormalizedPresentationExistence μ n (singletons n)
    χ'.fineBlocks χ'.fineBlocks_admissible κ
  obtain ⟨Z, hZ⟩ := realUnnormalizedPresentationExistence μ n (singletons n)
    χ.fineBlocks χ.fineBlocks_admissible ρ₃
  have hdY : Differentiable ℂ (fun sp => Y.den (singletonParameter B' sp)) :=
    Y.den_differentiable.comp
      (differentiable_pi.2 fun p => differentiable_apply (B'.coordinateBlock p))
  have hYne : ∃ sp, Y.den (singletonParameter B' sp) ≠ 0 :=
    (restricted_den_openDense χ' hY).2.nonempty
  have hreg := openDense_inter (openDense_den P)
    (openDense_inter (regularLocus_permuted Q.den_differentiable Q.den_ne_zero σ)
    (openDense_inter (openDense_den R) (openDense_inter (openDense_den U)
    (openDense_inter (regularLocus_permuted V.den_differentiable V.den_ne_zero σ)
    (openDense_inter (openDense_den W)
    (openDense_inter (restricted_den_openDense χ hX)
    (openDense_inter (regularLocus_permuted hdY hYne σ) (restricted_den_openDense χ hZ))))))))
  have hopen := isOpen_nonrealDifferences dss
  refine clearedComposition_of_values_on_open P Q R (fun i => (hπ' i).2)
    (hopen.inter hreg.1) (hreg.2.inter_open_nonempty _ hopen (nonrealDifferences_nonempty dss)) ?_
  rintro s ⟨hs, ⟨hsP, hsQ, hsR, hsU, hsV, hsW, hsX, hsY, hsZ⟩⟩
  let sp := θ s
  let t := singletonParameter B s
  let t' := singletonParameter B' sp
  have ht' : permutedParameter (B := singletons n) ρ t = t' :=
    permutedParameter_singletonParameter B σ s
  have hs' : NonrealDifferences dss' sp := nonrealDifferences_permuted hs σ
  have hcs := (normalizingFactors_ne_zero_of_nonreal_lists a σ dss s
    (nonrealDifferences_inversions hs σ)).1
  have hcsp := (normalizingFactors_ne_zero_of_nonreal_lists a σ' dss' sp
    (nonrealDifferences_inversions hs' σ')).1
  have hcs₃ := (normalizingFactors_ne_zero_of_nonreal_lists a (σ' * σ) dss s
    (nonrealDifferences_inversions hs (σ' * σ))).1
  have hft : normalizingNumerator PS ρ (fun p => [e p]) t ≠ 0 ∧
      normalizingDenominator PS ρ (fun p => [e p]) a t ≠ 0 :=
    refinementNormalizingFactors_ne_zero a σ dss hlen s (nonrealDifferences_inversions hs σ)
  have hft' : normalizingNumerator PS κ (fun p => [e' p]) t' ≠ 0 ∧
      normalizingDenominator PS κ (fun p => [e' p]) a t' ≠ 0 :=
    refinementNormalizingFactors_ne_zero (B := B') a σ' dss' (fun k => hlen (σ⁻¹ k)) sp
      (nonrealDifferences_inversions hs' σ')
  have hft₃ : normalizingNumerator PS ρ₃ (fun p => [e p]) t ≠ 0 ∧
      normalizingDenominator PS ρ₃ (fun p => [e p]) a t ≠ 0 :=
    refinementNormalizingFactors_ne_zero a (σ' * σ) dss hlen s
      (nonrealDifferences_inversions hs (σ' * σ))
  have hn' : normalizingNumerator PS κ (fun p => [e (ρ⁻¹ p)]) t' ≠ 0 := by
    rw [hee']
    exact hft'.1
  refine ⟨hsP, hsQ, hsR, LinearMap.ext fun b => ?_⟩
  obtain ⟨f, rfl⟩ := hL.left_quotient.toLinearMap_surjective s t rfl b
  let z : inducedKFinite χ'.fineBlocks t' := ⟨((X.value t).val f).val, by
    rw [← hχr, ← ht']
    exact ((X.value t).val f).2⟩
  have hz₀ : (U.value s).val (hL.left_quotient.toLinearMap s t rfl f) =
      hL'.left_quotient.toLinearMap sp t' rfl z :=
    (value_quotient_square χ D hL.left_quotient L' hX hU hsX hsU f).trans (Subtype.ext rfl)
  let q₂ := L''.toLinearMap (permutedParameter (B := B') σ' sp)
    (permutedParameter (B := singletons n) κ t') (permutedParameter_singletonParameter B' σ' sp)
  have hz₁ : (V.value sp).val (hL'.left_quotient.toLinearMap sp t' rfl z) =
      q₂ ((Y.value t').val z) :=
    value_quotient_square χ' D' hL'.left_quotient L'' hY hV hsY hsV z
  let q₃ := L₃.toLinearMap (permutedParameter (σ' * σ) s)
    (permutedParameter (B := singletons n) ρ₃ t)
    (permutedParameter_singletonParameter B (σ' * σ) s)
  have hz₂ : (W.value s).val (hL.left_quotient.toLinearMap s t rfl f) =
      q₃ ((Z.value t).val f) :=
    value_quotient_square χ D hL.left_quotient L₃ hZ hW hsZ hsW f
  have hfine := fine_composition_value χ.fineBlocks_admissible hρ₃ hχr.symm a e he he'
    hX hY hZ ht'.symm hsX hsY hsZ hft.1 hn' hft₃.1 f z rfl
  -- the scalar identity
  let g : Fin B.length × Fin B.length → ℂ := fun ij =>
    realListSwapScalar a (dss ij.1) (dss ij.2) (s ij.1 - s ij.2)
  let h : Fin B.length × Fin B.length → ℂ := fun ij =>
    realListSwapScalar a ((cs ij.1).map RealBlock.character) ((cs ij.2).map RealBlock.character)
      (s ij.1 - s ij.2)
  have hgh : ∀ ij ∈ permutationInversions B.length σ,
      ij ∉ permutationInversions B.length (σ' * σ) →
        g ij * g (ij.2, ij.1) = h ij * h (ij.2, ij.1) := by
    intro ij hij _
    have hne := ((mem_permutationInversions_iff B.length σ ij).mp hij).1.ne
    have hr := realListSwapScalar_refine a (dss ij.1) (dss ij.2) (hw ij.1) (hw ij.2)
      (s ij.1 - s ij.2) (hs ij.1 ij.2 hne)
    have hneg : s ij.2 - s ij.1 = -(s ij.1 - s ij.2) := (neg_sub _ _).symm
    change realListSwapScalar a (dss ij.1) (dss ij.2) (s ij.1 - s ij.2) *
        realListSwapScalar a (dss ij.2) (dss ij.1) (s ij.2 - s ij.1) =
      realListSwapScalar a ((cs ij.1).map RealBlock.character)
          ((cs ij.2).map RealBlock.character) (s ij.1 - s ij.2) *
        realListSwapScalar a ((cs ij.2).map RealBlock.character)
          ((cs ij.1).map RealBlock.character) (s ij.2 - s ij.1)
    rw [hneg]
    exact hr.symm
  have hc := prod_permutationInversions_cross σ σ' g h hgh
  have c₁ : normalizingDenominator PS σ dss a s / normalizingNumerator PS σ dss s =
      ∏ ij ∈ permutationInversions B.length σ, g ij := normalizingRatio_eq_prod σ dss a s
  have c₂ : normalizingDenominator PS σ' dss' a sp / normalizingNumerator PS σ' dss' sp =
      ∏ kl ∈ permutationInversions B.length σ', g (σ⁻¹ kl.1, σ⁻¹ kl.2) :=
    normalizingRatio_eq_prod σ' dss' a sp
  have c₃ : normalizingDenominator PS (σ' * σ) dss a s /
      normalizingNumerator PS (σ' * σ) dss s =
      ∏ ij ∈ permutationInversions B.length (σ' * σ), g ij :=
    normalizingRatio_eq_prod (σ' * σ) dss a s
  have r₁ : normalizationRatio a ρ e t = ∏ ij ∈ permutationInversions B.length σ, h ij :=
    normalizationRatio_refinement_eq a σ cs hlen s
  have r₂ : normalizationRatio a κ (fun p => e (ρ⁻¹ p)) t' =
      ∏ kl ∈ permutationInversions B.length σ', h (σ⁻¹ kl.1, σ⁻¹ kl.2) :=
    (congrArg (fun d => normalizationRatio a κ d t') hee).trans
      (normalizationRatio_refinement_eq (B := B') a σ' (fun k => cs (σ⁻¹ k))
        (fun k => hlen (σ⁻¹ k)) sp)
  have r₃ : normalizationRatio a ρ₃ e t =
      ∏ ij ∈ permutationInversions B.length (σ' * σ), h ij :=
    normalizationRatio_refinement_eq a (σ' * σ) cs hlen s
  have hsc : normalizationRatio a ρ₃ e t *
      (normalizingDenominator PS σ dss a s / normalizingNumerator PS σ dss s *
        (normalizingDenominator PS σ' dss' a sp / normalizingNumerator PS σ' dss' sp)) =
      normalizingDenominator PS (σ' * σ) dss a s / normalizingNumerator PS (σ' * σ) dss s *
        (normalizationRatio a ρ e t * normalizationRatio a κ (fun p => e (ρ⁻¹ p)) t') := by
    rw [c₁, c₂, c₃, r₁, r₂, r₃]
    linear_combination hc
  have hr₃ : normalizationRatio a ρ₃ e t ≠ 0 := div_ne_zero hft₃.2 hft₃.1
  -- the final comparison
  have hPv := value_eq_listRatio_smul hPU hcs hsP hsU
  have hQv := value_eq_listRatio_smul hQV hcsp hsQ hsV
  have hRv := value_eq_listRatio_smul hRW hcs₃ hsR hsW
  let b₀ := hL.left_quotient.toLinearMap s t rfl f
  have hcoarse : (Q.value sp).val ((P.value s).val b₀) =
      (normalizingDenominator PS σ dss a s / normalizingNumerator PS σ dss s *
        (normalizingDenominator PS σ' dss' a sp / normalizingNumerator PS σ' dss' sp)) •
        q₂ ((Y.value t').val z) := by
    rw [hPv, hQv, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul]
    rw [hz₀, hz₁, mul_comm]
  have hcoarse₃ : (R.value s).val b₀ =
      (normalizingDenominator PS (σ' * σ) dss a s / normalizingNumerator PS (σ' * σ) dss s) •
        q₃ ((Z.value t).val f) := by
    rw [hRv, LinearMap.smul_apply]
    rw [hz₂]
  have key : (normalizingDenominator PS σ dss a s / normalizingNumerator PS σ dss s *
        (normalizingDenominator PS σ' dss' a sp / normalizingNumerator PS σ' dss' sp)) •
        ((Y.value t').val z).val =
      (normalizingDenominator PS (σ' * σ) dss a s / normalizingNumerator PS (σ' * σ) dss s) •
        ((Z.value t).val f).val := by
    apply smul_right_injective _ hr₃
    change normalizationRatio a ρ₃ e t • (_ • ((Y.value t').val z).val) =
      normalizationRatio a ρ₃ e t • (_ • ((Z.value t).val f).val)
    rw [smul_smul, hsc, mul_smul, hfine, smul_smul, smul_smul, mul_comm]
  apply Subtype.ext
  change ((Q.value sp).val ((P.value s).val b₀)).val = ((R.value s).val b₀).val
  rw [hcoarse, hcoarse₃, ← q₂.map_smul, ← q₃.map_smul]
  change ((D.permute σ).permute σ').transform
      ((normalizingDenominator PS σ dss a s / normalizingNumerator PS σ dss s *
        (normalizingDenominator PS σ' dss' a sp / normalizingNumerator PS σ' dss' sp)) •
        ((Y.value t').val z).val) =
    (D.permute (σ' * σ)).transform
      ((normalizingDenominator PS (σ' * σ) dss a s / normalizingNumerator PS (σ' * σ) dss s) •
        ((Z.value t).val f).val)
  rw [key]
  rfl

/-- The cleared normalized cocycle over `ℝ`. -/
theorem realNormalizedCocycleFor : NormalizedCocycleFor ℝ realParameterSystem :=
  fun a _ _ _ hπ σ σ' => realNormalizedCocycleAt a hπ σ σ'

end Langlands.NormalizedIntertwining.Archimedean
