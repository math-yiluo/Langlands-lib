import Langlands.Endoscopy.TwistedGL.RowComparisonStatement
import Langlands.Endoscopy.TwistedGL.RowPairFactorsProof
import Langlands.Representation.NormalizedIntertwining.SegmentRunSwapMove

/-! # Normalized operators through row maps -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open _root_.CategoryTheory Filter MeasureTheory GeneralLinear Geometric HarmonicAnalysis
  NormalizedIntertwining Classification RankinSelberg
open scoped _root_.Topology

universe u v

section Products

variable {N : ℕ} (B : BlockShape N) (S : BlockRefinement B) (v : ∀ i, Fin (S i).length → ℝ)
  (σ : Equiv.Perm (Fin B.length))

/-- Products over the inversions of `σ` of pair functions that factor over the refined pairs,
with the shifts `v_{i,a} - v_{j,b}`, are the products over the inversions of the refined
permutation at the refined parameters. -/
theorem prod_inversions_eq_refined
    (g : Fin B.length → Fin B.length → ℂ → ℂ)
    (h : Fin (B.flatten S).length → Fin (B.flatten S).length → ℂ → ℂ)
    (hgh : ∀ ij ∈ permutationInversions B.length σ, ∀ z : ℂ,
      g ij.1 ij.2 z = ∏ a : Fin (S ij.1).length, ∏ b : Fin (S ij.2).length,
        h (B.flattenBlockEquiv S ⟨ij.1, a⟩) (B.flattenBlockEquiv S ⟨ij.2, b⟩)
          (z + (v ij.1 a : ℂ) - (v ij.2 b : ℂ)))
    (c : ℂ) (s : Fin B.length → ℂ) :
    ∏ ij ∈ permutationInversions B.length σ, g ij.1 ij.2 (c + s ij.1 - s ij.2) =
      ∏ kl ∈ permutationInversions (B.flatten S).length (refinedPermutation B S σ),
        h kl.1 kl.2 (c + refinedParameter B S v s kl.1 - refinedParameter B S v s kl.2) := by
  let f := B.flattenBlockEquiv S
  let R (kl : Fin (B.flatten S).length × Fin (B.flatten S).length) : ℂ :=
    h kl.1 kl.2 (c + refinedParameter B S v s kl.1 - refinedParameter B S v s kl.2)
  rw [← Finset.prod_coe_sort, ← Finset.prod_coe_sort (f := R),
    ← Fintype.prod_equiv (refinedInversionEquiv B S σ)
      (fun q => R (refinedInversionEquiv B S σ q).val) (fun kl => R kl.val) (fun _ => rfl),
    Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun ij _ => ?_
  rw [Fintype.prod_prod_type, hgh ij.val ij.property]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
  change h (f ⟨ij.val.1, a⟩) (f ⟨ij.val.2, b⟩) (c + s ij.val.1 - s ij.val.2 +
      (v ij.val.1 a : ℂ) - (v ij.val.2 b : ℂ)) =
    h (f ⟨ij.val.1, a⟩) (f ⟨ij.val.2, b⟩) (c + refinedParameter B S v s (f ⟨ij.val.1, a⟩) -
      refinedParameter B S v s (f ⟨ij.val.2, b⟩))
  have f_parameter (q : (i : Fin B.length) × Fin (S i).length) :
      refinedParameter B S v s (f q) = s q.1 + (v q.1 q.2 : ℂ) :=
    congrArg (fun q => s q.1 + (v q.1 q.2 : ℂ)) (f.symm_apply_apply q)
  rw [f_parameter, f_parameter]
  congr 1
  ring

end Products

section Rows

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
  (δ : ∀ i, Blocks.{u, max u v} F.canonicalTopologicalData (S i))
  (v : ∀ i, Fin (S i).length → ℝ) (J : Blocks.{u, max u v} F.canonicalTopologicalData B)

/-- For tempered rows, the normalized operator of the refined permutation has a restriction
along the refined parameters. -/
theorem exists_rowRestrictedPresentation (hT : TemperedRows F B S δ)
    (σ : Equiv.Perm (Fin B.length)) :
    ∃ P, IsRestrictedPresentation (IsNormalizedPresentation.{u, v} F ψ ν (B := B.flatten S)
      (refinedPermutation B S σ) (firstBlocks F B S δ)) (refinedParameter B S v) P := by
  obtain ⟨c', hc'⟩ := exists_refinedChamber_bound B S σ v 0
  obtain ⟨s₀, hs₀⟩ := exists_inversionChamber σ c'
  obtain ⟨P₀, hP₀, hreg⟩ := (temperedStrictHolomorphy.{u, v} p F ψ ν n (B.flatten S)
    (firstBlocks F B S δ)
    (fun k => hT ((B.flattenBlockEquiv S).symm k).1 ((B.flattenBlockEquiv S).symm k).2)
    (refinedPermutation B S σ) (refinedParameter B S v s₀) (hc' s₀ hs₀)).1
  have hθ := refinedParameter_affine B S v
  exact ⟨P₀.affineRestrict (refinedParameter B S v) _ _ hθ ⟨s₀, hreg⟩,
    P₀, hP₀, P₀.isRestrictionOf_affineRestrict _ _ _ hθ ⟨s₀, hreg⟩⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- The cleared identity between the restricted fine operator and the coarse operator on the
row quotients, given the shifted pair factors of the rows. -/
theorem rowComparison_cleared_eq (hT : TemperedRows F B S δ)
    (hPair : HasRefinedPairPolynomials.{u, v} F ψ ν B S J δ v)
    (hEps : ∀ (i j : Fin B.length) (e : ℂˣ × ℤ)
      (b : Fin (S i).length → Fin (S j).length → ℂˣ × ℤ),
      IsBlockPairEpsilonFactor.{u, v} F ψ ν (J i) (contragredientBlock J j) e →
      (∀ a d, IsBlockPairEpsilonFactor.{u, v} F ψ ν (δ i a) (contragredientBlock (δ j) d)
        (b a d)) →
      ∀ z : ℂ, epsilonMonomial F.canonicalTopologicalData.residueCardinality e.1 e.2 z =
        ∏ a, ∏ d, epsilonMonomial F.canonicalTopologicalData.residueCardinality
          (b a d).1 (b a d).2 (z + (v i a : ℂ) - (v j d : ℂ)))
    (σ : Equiv.Perm (Fin B.length)) :
    let H := IsRestrictedPresentation (IsNormalizedPresentation.{u, v} F ψ ν (B := B.flatten S)
      (refinedPermutation B S σ) (firstBlocks F B S δ)) (refinedParameter B S v)
    ∀ (q : RowMaps F B S δ v J) P, H P → ∀ R,
      IsNormalizedPresentation.{u, v} F ψ ν (B := B) σ J R →
      ∀ t f, R.denAt t • fromPermutedRows F B S δ v J q σ t (P.num t f) =
        P.denAt t • R.num t (fromRows F B S δ v J q t f) := by
  intro H q P hP R hR
  let T := F.canonicalTopologicalData
  let := T.topology
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let μ : Measure F.Carrier := ν.val.measure
  let : μ.IsAddHaarMeasure := ν.val.isAddHaar
  let Y : Blocks.{u, max u v} T B := refinedBlocks T B S δ v
  let D := firstBlocks F B S δ
  let τ := refinedPermutation B S σ
  let tt : (Fin B.length → ℂ) → Fin (B.flatten S).length → ℂ := refinedParameter B S v
  let f := B.flattenBlockEquiv S
  let eY : ∀ i, Y i ≅ T.twistedProductInduced (S i) (δ i) (v i) := fun _ => Iso.refl _
  let sourceEquiv := fun t => refinementSourceEquiv T B S Y δ v t eY
  let targetEquiv := fun t => refinementTargetEquiv T B S σ Y δ v t eY
  let Indσ := fun t => inducedBlockMap (T := T) (B := permutedShape B σ)
    (π := permutedBlocks σ Y) (π' := permutedBlocks σ J) (fun i => q (σ⁻¹ i))
    (permutedParameter σ t)
  let Ind := fun t => inducedBlockMap (T := T) (B := B) (π := Y) (π' := J) q t
  obtain ⟨LJ, eJ, UJ, hfJ, hUJ, hReq⟩ := hR
  obtain ⟨P₀, hP₀, hcont, hdense, hres⟩ := hP
  obtain ⟨L', e', U', hf', hU', hP₀eq⟩ := hP₀
  have hregU' : ∃ s, U'.IsRegularAt (tt s) :=
    exists_regular_refinedParameter_of_unnormalized T B S σ δ v U' (μ := μ) hU'
  have hYadm : ∀ i, (Y i).IsAdmissible := fun i =>
    Parabolic.normalizedInductionAdmissibility F T _ _ _
      (FiniteTensor.isAdmissible_external _ fun k =>
        (isAdmissible_twist_iff _ _ (T.isOpen_ker_determinantPowerCharacter _ _)).mpr
          (hT i k).2.1)
  let UY := refinementPullback T B S σ Y δ v eY U' hregU'
  have hUY : IsUnnormalizedPresentation μ σ Y UY :=
    isUnnormalizedPresentation_refinementPullback T B S σ Y δ v eY U' hregU' (μ := μ) hU' hYadm
  have hUJ' : IsUnnormalizedPresentation μ σ J UJ := hUJ
  have hcross := unnormalized_inducedBlockMap_cross_eq (μ := μ) σ q hUY hUJ'
  -- the pair factors of the rows are the shifted products of the refined pair factors
  have hEpair : ∀ ij ∈ permutationInversions B.length σ, ∀ z : ℂ,
      epsilonMonomial T.residueCardinality (eJ ij.1 ij.2).1 (eJ ij.1 ij.2).2 z =
        ∏ a : Fin (S ij.1).length, ∏ b : Fin (S ij.2).length,
          epsilonMonomial T.residueCardinality (e' (f ⟨ij.1, a⟩) (f ⟨ij.2, b⟩)).1
            (e' (f ⟨ij.1, a⟩) (f ⟨ij.2, b⟩)).2 (z + (v ij.1 a : ℂ) - (v ij.2 b : ℂ)) := by
    rintro ⟨i, j⟩ hij z
    have hQ (a : Fin (S i).length) (b : Fin (S j).length) :
        IsBlockPairEpsilonFactor.{u, v} F ψ ν (δ i a) (contragredientBlock (δ j) b)
          (e' (f ⟨i, a⟩) (f ⟨j, b⟩)) := by
      have hab := (hf' (f ⟨i, a⟩, f ⟨j, b⟩)
        ((mem_refinedPermutationInversions_iff B S σ ⟨i, a⟩ ⟨j, b⟩).mpr hij)).2
      let cert (ai bj : (k : Fin B.length) × Fin (S k).length) : Prop :=
        IsBlockPairEpsilonFactor.{u, v} F ψ ν (δ ai.1 ai.2)
          (contragredientBlock (δ bj.1) bj.2) (e' (f ⟨i, a⟩) (f ⟨j, b⟩))
      have h := congrArg₂ cert (f.symm_apply_apply ⟨i, a⟩) (f.symm_apply_apply ⟨j, b⟩)
      exact h.mp hab
    exact hEps i j (eJ i j) _ (hfJ (i, j) hij).2 hQ z
  have hN (s : Fin B.length → ℂ) :
      normalizingNumerator T σ LJ s = normalizingNumerator T τ L' (tt s) :=
    refinement_eval_inversionProduct_of_pairs σ hPair LJ eJ L' e' hfJ hf' 1 s
  have hD (s : Fin B.length → ℂ) :
      normalizingDenominator T σ LJ eJ s = normalizingDenominator T τ L' e' (tt s) := by
    have hpoly := refinement_eval_inversionProduct_of_pairs σ hPair LJ eJ L' e' hfJ hf' 0 s
    have heps := prod_inversions_eq_refined B S v σ
      (fun i j z => epsilonMonomial T.residueCardinality (eJ i j).1 (eJ i j).2 z)
      (fun k l z => epsilonMonomial T.residueCardinality (e' k l).1 (e' k l).2 z) hEpair 0 s
    simp only [zero_add] at hpoly heps
    rw [normalizingDenominator_eq_poly_mul_epsilon T σ,
      normalizingDenominator_eq_poly_mul_epsilon T τ, regularEval_inversionEpsilonRegular,
      regularEval_inversionEpsilonRegular, hpoly, heps]
  -- the two composite families, both from `I(Y, t)` to `I(σJ, σt)`
  let R₁ := (P.precompChart (θ₀ := fun t => t) (fun t => (sourceEquiv t).toIntertwiningMap)
      (mapCompactChart (refinementCoefficientEval T B S Y δ v eY))
      (compactRestriction_refinementSourceEquiv T B S Y δ v eY)).postcompChart
    (fun t => (Indσ t).comp (targetEquiv t).symm.toIntertwiningMap)
    ((compactBlockMap (B := permutedShape B σ) (π := permutedBlocks σ Y)
        (π' := permutedBlocks σ J) (fun i => q (σ⁻¹ i))).comp
      (inverseCompactChart (T := T) (B := permutedShape B σ)
        (D := permutedShape (B.flatten S) τ) (π := permutedBlocks σ Y)
        (δ := permutedBlocks τ D) (s := permutedParameter σ)
        (t := fun s => permutedParameter τ (tt s)) (0 : Fin B.length → ℂ) targetEquiv))
    (fun t g => (compactRestriction_inducedBlockMap (B := permutedShape B σ)
        (π := permutedBlocks σ Y) (π' := permutedBlocks σ J) (fun i => q (σ⁻¹ i))
        (permutedParameter σ t) ((targetEquiv t).symm g)).trans
      (congrArg (compactBlockMap (B := permutedShape B σ) (π := permutedBlocks σ Y)
        (π' := permutedBlocks σ J) (fun i => q (σ⁻¹ i)))
        (inverseCompactChart_apply (T := T) (B := permutedShape B σ)
          (D := permutedShape (B.flatten S) τ) (π := permutedBlocks σ Y)
          (δ := permutedBlocks τ D) (s := permutedParameter σ)
          (t := fun s => permutedParameter τ (tt s)) (0 : Fin B.length → ℂ) targetEquiv
          (mapCompactChart (refinementTargetCoefficientEval T B S σ Y δ v eY))
          (compactRestriction_refinementTargetEquiv T B S σ Y δ v eY) t g).symm))
  let R₂ := R.precompChart (θ₀ := fun t => t) (fun t => Ind t) (compactBlockMap q)
    (fun t g => compactRestriction_inducedBlockMap _ _ g)
  -- an open set on which every denominator is nonzero
  obtain ⟨cJ, hcJ⟩ := hUJ'
  obtain ⟨cY, hcY⟩ := hUY
  let C := {s : Fin B.length → ℂ |
    ∀ ij ∈ permutationInversions B.length σ, max cJ cY < (s ij.1 - s ij.2).re}
  have hC : IsOpen C := isOpen_inversionChamber σ (max cJ cY)
  obtain ⟨s₀, hs₀⟩ := exists_inversionChamber σ (max cJ cY)
  have hNd := isOpen_dense_normalizingNumerator T σ LJ (fun ij hij => (hfJ ij hij).1.ne_zero)
  have hW : IsOpen (C ∩ {s | normalizingNumerator T σ LJ s ≠ 0}) := hC.inter hNd.1
  obtain ⟨s₁, hs₁⟩ := hNd.2.inter_open_nonempty C hC ⟨s₀, hs₀⟩
  obtain ⟨t₁, ht₁⟩ := hdense.inter_open_nonempty _ hW ⟨s₁, hs₁⟩
  have hP₀cont : Continuous fun t => P₀.denAt (tt t) :=
    (continuousOn_univ.mp (analyticOnNhd_regularEval T P₀.den).continuousOn).comp hcont
  have hV : IsOpen ((C ∩ {s | normalizingNumerator T σ LJ s ≠ 0}) ∩
      {t | P₀.denAt (tt t) ≠ 0}) :=
    hW.inter (isOpen_ne_fun hP₀cont continuous_const)
  have h := R₁.cross_eq_of_eventually_cross_eq R₂ (t₀ := t₁) (by
    filter_upwards [hV.mem_nhds ht₁] with t ⟨⟨htc, hNt⟩, hP₀t⟩
    have hJt := (hcJ t fun ij hij => lt_of_le_of_lt (le_max_left _ _) (htc ij hij)).1
    have hYt := (hcY t fun ij hij => lt_of_le_of_lt (le_max_right _ _) (htc ij hij)).1
    change UJ.denAt t ≠ 0 at hJt
    change UY.denAt t ≠ 0 at hYt
    rw [refinementPullback_denAt] at hYt
    change normalizingNumerator T σ LJ t ≠ 0 at hNt
    change P₀.denAt (tt t) ≠ 0 at hP₀t
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro g
    change R.denAt t • Indσ t ((targetEquiv t).symm (P.num t (sourceEquiv t g))) =
      P.denAt t • R.num t (Ind t g)
    have e1 : (normalizingNumerator T σ LJ t * UJ.denAt t) • R.num t (Ind t g) =
        (R.denAt t * normalizingDenominator T σ LJ eJ t) • UJ.num t (Ind t g) := by
      have h := DFunLike.congr_fun (hReq t) (Ind t g)
      simpa only [Representation.IntertwiningMap.smul_apply] using h
    have e2 : UJ.denAt t • Indσ t ((targetEquiv t).symm (U'.num (tt t) (sourceEquiv t g))) =
        U'.denAt (tt t) • UJ.num t (Ind t g) := by
      have h := DFunLike.congr_fun (hcross t) g
      simp only [Representation.IntertwiningMap.smul_apply,
        Representation.IntertwiningMap.comp_apply] at h
      rw [refinementPullback_denAt, refinementPullback_num_apply] at h
      exact h
    have e3 : (normalizingNumerator T σ LJ t * U'.denAt (tt t)) •
          Indσ t ((targetEquiv t).symm (P₀.num (tt t) (sourceEquiv t g))) =
        (P₀.denAt (tt t) * normalizingDenominator T σ LJ eJ t) •
          Indσ t ((targetEquiv t).symm (U'.num (tt t) (sourceEquiv t g))) := by
      have h := DFunLike.congr_fun (hP₀eq (tt t)) (sourceEquiv t g)
      simp only [Representation.IntertwiningMap.smul_apply] at h
      have h' := congrArg (fun x => Indσ t ((targetEquiv t).symm x)) h
      simp only [map_smul] at h'
      rw [hN t, hD t]
      exact h'
    have e4 : P₀.denAt (tt t) • Indσ t ((targetEquiv t).symm (P.num t (sourceEquiv t g))) =
        P.denAt t • Indσ t ((targetEquiv t).symm (P₀.num (tt t) (sourceEquiv t g))) := by
      have h := DFunLike.congr_fun (hres t) (sourceEquiv t g)
      simp only [Representation.IntertwiningMap.smul_apply] at h
      have h' := congrArg (fun x => Indσ t ((targetEquiv t).symm x)) h
      simp only [map_smul] at h'
      exact h'
    have hm : normalizingNumerator T σ LJ t * UJ.denAt t * U'.denAt (tt t) *
        P₀.denAt (tt t) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hNt hJt) hYt) hP₀t
    apply smul_right_injective _ hm
    dsimp only
    generalize Indσ t ((targetEquiv t).symm (P.num t (sourceEquiv t g))) = A at e4 ⊢
    generalize Indσ t ((targetEquiv t).symm (P₀.num (tt t) (sourceEquiv t g))) = B0 at e3 e4
    generalize Indσ t ((targetEquiv t).symm (U'.num (tt t) (sourceEquiv t g))) = W at e2 e3
    generalize R.num t (Ind t g) = X at e1 ⊢
    generalize UJ.num t (Ind t g) = Z at e1 e2
    linear_combination (norm := module)
      (normalizingNumerator T σ LJ t * UJ.denAt t * U'.denAt (tt t) * R.denAt t) • e4 +
      (UJ.denAt t * R.denAt t * P.denAt t) • e3 +
      (R.denAt t * P.denAt t * P₀.denAt (tt t) * normalizingDenominator T σ LJ eJ t) • e2 -
      (P.denAt t * P₀.denAt (tt t) * U'.denAt (tt t)) • e1)
  intro t x
  have ht := DFunLike.congr_fun (h t) ((sourceEquiv t).symm x)
  change R.denAt t • Indσ t ((targetEquiv t).symm
      (P.num t (sourceEquiv t ((sourceEquiv t).symm x)))) =
    P.denAt t • R.num t (Ind t ((sourceEquiv t).symm x)) at ht
  rw [Representation.Equiv.apply_symm_apply] at ht
  exact ht

/-- `RowComparisonStatement` follows from the shifted pair factors of the rows. -/
theorem rowComparison_of_rowPairFactors (hRow : RowPairFactorsStatement.{u, v}) :
    RowComparisonStatement.{u, v} := by
  intro p _ F ψ ν n B S δ v J hT hv hJ σ
  obtain ⟨hPair, hEps⟩ := hRow F ψ ν B S δ v J hT hv hJ
  exact ⟨exists_rowRestrictedPresentation F ψ ν B S δ v hT σ,
    rowComparison_cleared_eq F ψ ν B S δ v J hT hPair hEps σ⟩

/-- For all row maps to irreducible quotients, the restricted presentation exists and the
normalized intertwining operators commute with the induced maps after clearing denominators. -/
theorem rowComparison : RowComparisonStatement.{u, v} :=
  rowComparison_of_rowPairFactors rowPairFactors.{u, v}

end Rows

end Langlands.Endoscopy.TwistedGL
