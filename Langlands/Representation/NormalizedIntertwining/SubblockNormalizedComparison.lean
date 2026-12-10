import Langlands.Representation.NormalizedIntertwining.RefinedIntertwiningAtPointProof
import Langlands.Representation.NormalizedIntertwining.SubblockUnnormalizedComparison
import Langlands.Representation.Parabolic.NormalizedAdmissibilityProof
import Langlands.Representation.NormalizedIntertwining.CocycleRegular
import Langlands.Representation.NormalizedIntertwining.RefinementTargetEquiv
import Langlands.Representation.Twist.AdmissibilityProof
import Langlands.Representation.Tensor.FiniteProperties

/-!
# Normalized operators on subrepresentations of refined products

Blocks `J_i` map by intertwining maps `ι_i` into the products `Y_i = i(ν^{v_i} δ_i)`. Through
the induced maps `I(J, t) → I(Y, t) ≅ I(δ, t̃)` and the same for the permuted data, the
normalized operator `N(σ, J, t)` agrees with the normalized operator `N(τ, δ, t̃)` of the
refined data, as an identity of cleared numerators at every `t`, up to a nowhere vanishing
factor (a ratio of epsilon monomials). When the `ι_i` are injective, the induced maps are
embeddings. This is MW's Lemma I.2 diagram with Remark I.2 (5). The pair L-polynomials of
the blocks `J_i` enter through the hypothesis `HasRefinedPairPolynomials`.
-/

noncomputable section

open CategoryTheory Filter MeasureTheory Polynomial
open scoped Topology BigOperators

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}

private theorem exists_chamber_normalizingNumerator_ne_zero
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

private theorem continuous_normalizingNumerator' (T : F.TopologicalData) {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (L : Fin m → Fin m → ℂ[X]) :
    Continuous (normalizingNumerator T σ L) := by
  unfold normalizingNumerator
  apply continuous_finsetProd
  intro ij _
  exact (L ij.1 ij.2).continuous.comp
    ((GodementJacquet.continuous_spectralPoint (zero_lt_one.trans T.residueCardinality_gt_one)).comp
      ((continuous_const.add (continuous_apply ij.1)).sub (continuous_apply ij.2)))

section Pair

variable (F ψ ν)
variable {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
  (δ : ∀ i, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S i))
  (v : ∀ i, Fin (S i).length → ℝ)

/-- The Rankin–Selberg denominator of `(J_i, J_j^∨)` is the product of the denominators of
`(δ_{i,a}, δ_{j,b}^∨)` at the parameters shifted by `v_{i,a} - v_{j,b}`. -/
def HasRefinedPairPolynomials : Prop :=
  ∀ (i j : Fin B.length) (P : ℂ[X]) (Q : Fin (S i).length → Fin (S j).length → ℂ[X]),
    IsBlockPairLPolynomial.{uF, uV} F ψ ν (J i) (contragredientBlock J j) P →
    (∀ a b, IsBlockPairLPolynomial.{uF, uV} F ψ ν (δ i a) (contragredientBlock (δ j) b)
      (Q a b)) →
    ∀ z : ℂ, P.eval (spectralPoint F.canonicalTopologicalData.residueCardinality z) =
      ∏ a, ∏ b, (Q a b).eval (spectralPoint F.canonicalTopologicalData.residueCardinality
        (z + (v i a : ℂ) - (v j b : ℂ)))

variable {F ψ ν B S J δ v}

set_option maxHeartbeats 1500000 in
private theorem eval_inversionPairPolynomial_of_pairs (σ : Equiv.Perm (Fin B.length))
    (hPair : HasRefinedPairPolynomials.{uF, uV} F ψ ν B S J δ v)
    (L : Fin B.length → Fin B.length → ℂ[X]) (e : Fin B.length → Fin B.length → ℂˣ × ℤ)
    (L' : Fin (B.flatten S).length → Fin (B.flatten S).length → ℂ[X])
    (e' : Fin (B.flatten S).length → Fin (B.flatten S).length → ℂˣ × ℤ)
    (hL : IsInversionPairFactors.{uF, uV} F ψ ν σ J L e)
    (hL' : IsInversionPairFactors.{uF, uV} F ψ ν (refinedPermutation B S σ)
      (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ) L' e')
    (ij : ↥(permutationInversions B.length σ)) (z : ℂ) :
    (L ij.val.1 ij.val.2).eval (spectralPoint F.canonicalTopologicalData.residueCardinality z) =
      ∏ a : Fin (S ij.val.1).length, ∏ b : Fin (S ij.val.2).length,
        (L' (B.flattenBlockEquiv S ⟨ij.val.1, a⟩) (B.flattenBlockEquiv S ⟨ij.val.2, b⟩)).eval
          (spectralPoint F.canonicalTopologicalData.residueCardinality
            (z + (v ij.val.1 a : ℂ) - (v ij.val.2 b : ℂ))) := by
  let := F.canonicalTopologicalData.topology
  rcases ij with ⟨⟨i, j⟩, hij⟩
  let f := B.flattenBlockEquiv S
  let Q : Fin (S i).length → Fin (S j).length → ℂ[X] := fun a b => L' (f ⟨i, a⟩) (f ⟨j, b⟩)
  have hQ (a : Fin (S i).length) (b : Fin (S j).length) :
      IsBlockPairLPolynomial.{uF, uV} F ψ ν (δ i a) (contragredientBlock (δ j) b) (Q a b) := by
    have hab := (hL' (f ⟨i, a⟩, f ⟨j, b⟩)
      ((mem_refinedPermutationInversions_iff B S σ ⟨i, a⟩ ⟨j, b⟩).mpr hij)).1
    let cert (ai bj : (k : Fin B.length) × Fin (S k).length) : Prop :=
      IsBlockPairLPolynomial.{uF, uV} F ψ ν (δ ai.1 ai.2)
        (contragredientBlock (δ bj.1) bj.2) (Q a b)
    have h := congrArg₂ cert (f.symm_apply_apply ⟨i, a⟩) (f.symm_apply_apply ⟨j, b⟩)
    exact h.mp hab
  exact hPair i j (L i j) Q (hL (i, j) hij).1 hQ z

set_option maxHeartbeats 1200000 in
/-- The product of the polynomial denominators of `J`, at any fixed common shift, agrees
with the refined product at the repeated and shifted parameters. -/
theorem refinement_eval_inversionProduct_of_pairs (σ : Equiv.Perm (Fin B.length))
    (hPair : HasRefinedPairPolynomials.{uF, uV} F ψ ν B S J δ v)
    (L : Fin B.length → Fin B.length → ℂ[X]) (e : Fin B.length → Fin B.length → ℂˣ × ℤ)
    (L' : Fin (B.flatten S).length → Fin (B.flatten S).length → ℂ[X])
    (e' : Fin (B.flatten S).length → Fin (B.flatten S).length → ℂˣ × ℤ)
    (hL : IsInversionPairFactors.{uF, uV} F ψ ν σ J L e)
    (hL' : IsInversionPairFactors.{uF, uV} F ψ ν (refinedPermutation B S σ)
      (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ) L' e')
    (c : ℂ) (s : Fin B.length → ℂ) :
    ∏ ij ∈ permutationInversions B.length σ,
        (L ij.1 ij.2).eval (spectralPoint F.canonicalTopologicalData.residueCardinality
          (c + s ij.1 - s ij.2)) =
      ∏ kl ∈ permutationInversions (B.flatten S).length (refinedPermutation B S σ),
        (L' kl.1 kl.2).eval (spectralPoint F.canonicalTopologicalData.residueCardinality
          (c + refinedParameter B S v s kl.1 - refinedParameter B S v s kl.2)) := by
  let f := B.flattenBlockEquiv S
  let R (kl : Fin (B.flatten S).length × Fin (B.flatten S).length) : ℂ :=
    (L' kl.1 kl.2).eval (spectralPoint F.canonicalTopologicalData.residueCardinality
      (c + refinedParameter B S v s kl.1 - refinedParameter B S v s kl.2))
  rw [← Finset.prod_coe_sort, ← Finset.prod_coe_sort (f := R),
    ← Fintype.prod_equiv (refinedInversionEquiv B S σ)
      (fun q => R (refinedInversionEquiv B S σ q).val) (fun kl => R kl.val) (fun _ => rfl),
    Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun ij _ => ?_
  rw [Fintype.prod_prod_type,
    eval_inversionPairPolynomial_of_pairs σ hPair L e L' e' hL hL' ij]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
  change (L' (f ⟨ij.val.1, a⟩) (f ⟨ij.val.2, b⟩)).eval
      (spectralPoint F.canonicalTopologicalData.residueCardinality (c + s ij.val.1 - s ij.val.2 +
        (v ij.val.1 a : ℂ) - (v ij.val.2 b : ℂ))) =
    (L' (f ⟨ij.val.1, a⟩) (f ⟨ij.val.2, b⟩)).eval
      (spectralPoint F.canonicalTopologicalData.residueCardinality
        (c + refinedParameter B S v s (f ⟨ij.val.1, a⟩) -
        refinedParameter B S v s (f ⟨ij.val.2, b⟩)))
  have f_parameter (q : (i : Fin B.length) × Fin (S i).length) :
      refinedParameter B S v s (f q) = s q.1 + (v q.1 q.2 : ℂ) :=
    congrArg (fun q => s q.1 + (v q.1 q.2 : ℂ)) (f.symm_apply_apply q)
  rw [f_parameter, f_parameter]
  congr 2
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- Through the induced maps `I(J, t) → I(Y, t) ≅ I(δ, t̃)` of the block maps `ι_i` and their
permuted versions, the normalized operator of `J` agrees with the restricted normalized
operator of the refined data, as an identity of cleared numerators at every `t`, up to a
nowhere vanishing factor. The induced maps are embeddings when the `ι_i` are injective. -/
theorem refinedSubblock_cleared_eq_of_pairs
    (hδ : ∀ i j, letI := F.canonicalTopologicalData.topology; IsAdmissible (δ i j).representation)
    (hPair : HasRefinedPairPolynomials.{uF, uV} F ψ ν B S J δ v)
    (ι : ∀ i, letI := F.canonicalTopologicalData.topology
      (J i).representation.IntertwiningMap
        (F.canonicalTopologicalData.twistedProductInduced (S i) (δ i) (v i)).representation)
    (σ : Equiv.Perm (Fin B.length)) :
    let T := F.canonicalTopologicalData
    let Y : Blocks.{uF, max uF uV} T B := fun i => T.twistedProductInduced (S i) (δ i) (v i)
    let D := Parabolic.flattenedSmoothFamily F T B S δ
    let τ := refinedPermutation B S σ
    let tt : (Fin B.length → ℂ) → Fin (B.flatten S).length → ℂ := refinedParameter B S v
    ∀ Q, IsNormalizedPresentation.{uF, uV} F ψ ν σ J Q →
    ∀ P, IsRestrictedPresentation (IsNormalizedPresentation.{uF, uV} F ψ ν τ D) tt P →
      ∃ a b : RegularFunction T (Fin B.length), (∀ t, regularEval T a t ≠ 0) ∧
        (∀ t, regularEval T b t ≠ 0) ∧ ∀ t (f : induced T B J t),
          (regularEval T a t * P.denAt t) • refinementTargetEquiv T B S σ Y δ v t (fun _ => Iso.refl _)
              (inducedBlockMap (B := permutedShape B σ) (π := permutedBlocks σ J)
                (π' := permutedBlocks σ Y) (fun i => ι (σ⁻¹ i)) (permutedParameter σ t)
                (Q.num t f)) =
            (regularEval T b t * Q.denAt t) • P.num t (refinementSourceEquiv T B S Y δ v t (fun _ => Iso.refl _)
              (inducedBlockMap (T := T) (B := B) (π := J) (π' := Y) ι t f)) := by
  intro T Y D τ tt Q hQ P hP
  let := T.topology
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let μ : Measure F.Carrier := ν.val.measure
  let : μ.IsAddHaarMeasure := ν.val.isAddHaar
  let eY : ∀ i, Y i ≅ T.twistedProductInduced (S i) (δ i) (v i) := fun _ => Iso.refl _
  let sourceEquiv := fun t => refinementSourceEquiv T B S Y δ v t eY
  let targetEquiv := fun t => refinementTargetEquiv T B S σ Y δ v t eY
  let Indσ := fun t => inducedBlockMap (B := permutedShape B σ) (π := permutedBlocks σ J)
    (π' := permutedBlocks σ Y) (fun i => ι (σ⁻¹ i)) (permutedParameter σ t)
  let Ind := fun t => inducedBlockMap (T := T) (B := B) (π := J) (π' := Y) ι t
  obtain ⟨LJ, eJ, UJ, hfJ, hUJ, hQeq⟩ := hQ
  obtain ⟨P₀, hP₀, ⟨hcont, hdense, hres⟩⟩ := hP
  obtain ⟨L', e', U', hf', hU', hP₀eq⟩ := hP₀
  have hregU' : ∃ q, U'.IsRegularAt (tt q) :=
    exists_regular_refinedParameter_of_unnormalized T B S σ δ v U' (μ := μ) hU'
  have hYadm : ∀ i, (Y i).IsAdmissible := fun i =>
    Parabolic.normalizedInductionAdmissibility F T _ _ _
      (FiniteTensor.isAdmissible_external _ fun k =>
        (isAdmissible_twist_iff _ _ (T.isOpen_ker_determinantPowerCharacter _ _)).mpr (hδ i k))
  let UY := refinementPullback T B S σ Y δ v eY U' hregU'
  have hUY : IsUnnormalizedPresentation μ σ Y UY :=
    isUnnormalizedPresentation_refinementPullback T B S σ Y δ v eY U' hregU' (μ := μ) hU' hYadm
  have hUJ' : IsUnnormalizedPresentation μ σ J UJ := hUJ
  have hcross := unnormalized_inducedBlockMap_cross_eq (μ := μ) σ ι hUJ' hUY
  -- the epsilon factors
  let cE := inversionEpsilonRegular T σ eJ
  let b := (B.flattenBlockEquiv S).symm
  let fE := regularFunctionAffinePullback T (fun k : Fin (B.flatten S).length => (b k).1)
    (fun k => (v (b k).1 (b k).2 : ℂ)) (inversionEpsilonRegular T τ e')
  have hfE (q : Fin B.length → ℂ) :
      regularEval T fE q = regularEval T (inversionEpsilonRegular T τ e') (tt q) :=
    regularEval_affinePullback T _ _ _ q
  have hfE₀ (q : Fin B.length → ℂ) : regularEval T fE q ≠ 0 := by
    rw [hfE]
    exact regularEval_inversionEpsilonRegular_ne_zero T τ e' (tt q)
  have hcE₀ (q : Fin B.length → ℂ) : regularEval T cE q ≠ 0 :=
    regularEval_inversionEpsilonRegular_ne_zero T σ eJ q
  have hN (q : Fin B.length → ℂ) :
      normalizingNumerator T σ LJ q = normalizingNumerator T τ L' (tt q) :=
    refinement_eval_inversionProduct_of_pairs σ hPair LJ eJ L' e' hfJ hf' 1 q
  have hD (q : Fin B.length → ℂ) :
      regularEval T cE q * normalizingDenominator T τ L' e' (tt q) =
        regularEval T fE q * normalizingDenominator T σ LJ eJ q := by
    have hpoly := refinement_eval_inversionProduct_of_pairs σ hPair LJ eJ L' e' hfJ hf' 0 q
    simp only [zero_add] at hpoly
    rw [normalizingDenominator_eq_poly_mul_epsilon T τ,
      normalizingDenominator_eq_poly_mul_epsilon T σ, hpoly, ← hfE q]
    change regularEval T cE q * (_ * regularEval T fE q) =
      regularEval T fE q * (_ * regularEval T cE q)
    ring
  -- the two composite families
  have hQden : ∃ t, regularEval T cE t * Q.denAt t ≠ 0 := by
    obtain ⟨s, hs⟩ := Q.den_ne_zero
    exact ⟨s, mul_ne_zero (hcE₀ s) hs⟩
  let R₁ := (Q.postcompChart (fun t => (targetEquiv t).toIntertwiningMap.comp (Indσ t))
      ((mapCompactChart (refinementTargetCoefficientEval T B S σ Y δ v eY)).comp
        (compactBlockMap (B := permutedShape B σ) (π := permutedBlocks σ J)
          (π' := permutedBlocks σ Y) (fun i => ι (σ⁻¹ i))))
      (fun t f => by
        change compactRestriction (targetEquiv t (Indσ t f)) = _
        rw [compactRestriction_refinementTargetEquiv]
        rfl)).scale fE cE hQden
  let R₂ := P.precompChart (fun t => (sourceEquiv t).toIntertwiningMap.comp (Ind t))
      ((mapCompactChart (refinementCoefficientEval T B S Y δ v eY)).comp (compactBlockMap ι))
      (fun t f => by
        change compactRestriction (sourceEquiv t (Ind t f)) = _
        rw [compactRestriction_refinementSourceEquiv, compactRestriction_inducedBlockMap]
        rfl)
  -- an open set on which every denominator is nonzero
  obtain ⟨cJ, hcJ⟩ := hUJ'
  obtain ⟨cY, hcY⟩ := hUY
  obtain ⟨s₀, hs₀, hN₀⟩ := exists_chamber_normalizingNumerator_ne_zero T σ (max cJ cY) LJ
    (fun ij hij => (hfJ ij hij).1.ne_zero)
  let W := {s : Fin B.length → ℂ |
    ∀ ij ∈ permutationInversions B.length σ, max cJ cY < (s ij.1 - s ij.2).re} ∩
      {s | normalizingNumerator T σ LJ s ≠ 0}
  have hW : IsOpen W := (isOpen_inversionChamber σ (max cJ cY)).inter
    (isOpen_ne_fun (continuous_normalizingNumerator' T σ LJ) continuous_const)
  have hP₀cont : Continuous fun t => P₀.denAt (tt t) :=
    (continuousOn_univ.mp (analyticOnNhd_regularEval T P₀.den).continuousOn).comp hcont
  have hV : IsOpen (W ∩ {t | P₀.denAt (tt t) ≠ 0}) :=
    hW.inter (isOpen_ne_fun hP₀cont continuous_const)
  obtain ⟨t₁, ht₁⟩ := hdense.inter_open_nonempty W hW ⟨s₀, hs₀, hN₀⟩
  have h := R₁.cross_eq_of_eventually_cross_eq R₂ (t₀ := t₁) (by
    filter_upwards [hV.mem_nhds ⟨ht₁.1, ht₁.2⟩] with t ⟨⟨htc, hNt⟩, hP₀t⟩
    have hJt := (hcJ t fun ij hij => lt_of_le_of_lt (le_max_left _ _) (htc ij hij)).1
    have hYt := (hcY t fun ij hij => lt_of_le_of_lt (le_max_right _ _) (htc ij hij)).1
    change UJ.denAt t ≠ 0 at hJt
    change UY.denAt t ≠ 0 at hYt
    rw [refinementPullback_denAt] at hYt
    change normalizingNumerator T σ LJ t ≠ 0 at hNt
    change P₀.denAt (tt t) ≠ 0 at hP₀t
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    have e1 : (normalizingNumerator T σ LJ t * UJ.denAt t) •
          targetEquiv t (Indσ t (Q.num t f)) =
        (Q.denAt t * normalizingDenominator T σ LJ eJ t) •
          targetEquiv t (Indσ t (UJ.num t f)) := by
      have h := DFunLike.congr_fun (hQeq t) f
      simp only [Representation.IntertwiningMap.smul_apply] at h
      have h' := congrArg (fun x => targetEquiv t (Indσ t x)) h
      simpa only [map_smul] using h'
    have e2 : U'.denAt (tt t) • targetEquiv t (Indσ t (UJ.num t f)) =
        UJ.denAt t • U'.num (tt t) (sourceEquiv t (Ind t f)) := by
      have h := DFunLike.congr_fun (hcross t) f
      simp only [Representation.IntertwiningMap.smul_apply,
        Representation.IntertwiningMap.comp_apply] at h
      have h' := congrArg (fun x => targetEquiv t x) h
      simp only [map_smul] at h'
      rw [refinementPullback_denAt, refinementPullback_num_apply,
        Representation.Equiv.apply_symm_apply] at h'
      exact h'
    have e3 : (normalizingNumerator T σ LJ t * U'.denAt (tt t)) •
          P₀.num (tt t) (sourceEquiv t (Ind t f)) =
        (P₀.denAt (tt t) * normalizingDenominator T τ L' e' (tt t)) •
          U'.num (tt t) (sourceEquiv t (Ind t f)) := by
      have h := DFunLike.congr_fun (hP₀eq (tt t)) (sourceEquiv t (Ind t f))
      simp only [Representation.IntertwiningMap.smul_apply] at h
      rw [hN t]
      exact h
    have e4 : P₀.denAt (tt t) • P.num t (sourceEquiv t (Ind t f)) =
        P.denAt t • P₀.num (tt t) (sourceEquiv t (Ind t f)) := by
      have h := DFunLike.congr_fun (hres t) (sourceEquiv t (Ind t f))
      simp only [Representation.IntertwiningMap.smul_apply] at h
      exact h
    have e5 : (regularEval T cE t * normalizingDenominator T τ L' e' (tt t)) •
          U'.num (tt t) (sourceEquiv t (Ind t f)) =
        (regularEval T fE t * normalizingDenominator T σ LJ eJ t) •
          U'.num (tt t) (sourceEquiv t (Ind t f)) := by
      rw [hD t]
    change P.denAt t • (regularEval T fE t • targetEquiv t (Indσ t (Q.num t f))) =
      (regularEval T cE t * Q.denAt t) • P.num t (sourceEquiv t (Ind t f))
    have hm : normalizingNumerator T σ LJ t * UJ.denAt t * U'.denAt (tt t) *
        P₀.denAt (tt t) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hNt hJt) hYt) hP₀t
    apply smul_right_injective _ hm
    dsimp only
    generalize targetEquiv t (Indσ t (Q.num t f)) = X at e1 ⊢
    generalize targetEquiv t (Indσ t (UJ.num t f)) = Z at e1 e2
    generalize P.num t (sourceEquiv t (Ind t f)) = Py at e4 ⊢
    generalize P₀.num (tt t) (sourceEquiv t (Ind t f)) = P₀y at e3 e4
    generalize U'.num (tt t) (sourceEquiv t (Ind t f)) = w at e2 e3 e5
    linear_combination (norm := module)
      (U'.denAt (tt t) * P₀.denAt (tt t) * P.denAt t * regularEval T fE t) • e1 +
      (P₀.denAt (tt t) * P.denAt t * regularEval T fE t * Q.denAt t *
        normalizingDenominator T σ LJ eJ t) • e2 -
      (normalizingNumerator T σ LJ t * UJ.denAt t * U'.denAt (tt t) * Q.denAt t *
        regularEval T cE t) • e4 -
      (UJ.denAt t * Q.denAt t * regularEval T cE t * P.denAt t) • e3 -
      (P₀.denAt (tt t) * P.denAt t * Q.denAt t * UJ.denAt t) • e5)
  refine ⟨fE, cE, hfE₀, hcE₀, fun t f => ?_⟩
  have ht := DFunLike.congr_fun (h t) f
  simp only [Representation.IntertwiningMap.smul_apply] at ht
  change P.denAt t • (regularEval T fE t • targetEquiv t (Indσ t (Q.num t f))) =
    (regularEval T cE t * Q.denAt t) • P.num t (sourceEquiv t (Ind t f)) at ht
  change (regularEval T fE t * P.denAt t) • targetEquiv t (Indσ t (Q.num t f)) =
    (regularEval T cE t * Q.denAt t) • P.num t (sourceEquiv t (Ind t f))
  rw [mul_comm, ← smul_smul]
  exact ht

end Pair

end Langlands.NormalizedIntertwining
