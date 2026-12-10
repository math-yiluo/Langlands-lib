import Langlands.Representation.NormalizedIntertwining.DiscretePairPoleReduction
import Langlands.Representation.NormalizedIntertwining.HolomorphyOnInversions
import Langlands.Representation.NormalizedIntertwining.PairFactorExistenceProof
import Langlands.Representation.NormalizedIntertwining.DiscretePairUnnormalizedCentralPresentation
import Langlands.Representation.NormalizedIntertwining.DiscretePairCutLPolynomial

/-! # Simple poles of the normalized transposition of two discrete blocks -/

noncomputable section

set_option autoImplicit false

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Classification RankinSelberg Unnormalized
open MeasureTheory MeasureTheory.Measure
open _root_.Polynomial

universe uF uV

private theorem simpleRoot_factor {L : ℂ[X]} (hL : L ≠ 0) {x : ℂ} (hx : x ≠ 0)
    (hm : L.rootMultiplicity x ≤ 1) (hr : L.eval x = 0) :
    ∃ R : ℂ[X], R.eval x ≠ 0 ∧ L = (1 - C x⁻¹ * X) * R := by
  have hmult : L.rootMultiplicity x = 1 :=
    le_antisymm hm ((rootMultiplicity_pos hL).2 hr)
  obtain ⟨D, hD, hDne⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd L hL x
  rw [hmult, pow_one] at hD
  have hlinear : C (-x) * (1 - C x⁻¹ * X) = X - C x := by
    rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ hx]
    simp only [C_neg, map_one]
    ring
  refine ⟨C (-x) * D, ?_, ?_⟩
  · rw [eval_mul, eval_C]
    exact mul_ne_zero (neg_ne_zero.mpr hx) (fun hz => hDne (dvd_iff_isRoot.2 hz))
  · rw [hD, ← hlinear]
    ring

private theorem cancel_cut_and_shifted_polynomial (L cut : ℂ[X]) {c x : ℂ}
    (hc : c ≠ 0) (hx : x ≠ 0) (hL : L ≠ 0) (hsimple : ∀ y, L.rootMultiplicity y ≤ 1)
    (hcut : cut.eval x = 0 → ∃ D : ℂ[X], D.eval x ≠ 0 ∧
      cut = (1 - C x⁻¹ * X) * D ∧ L.eval x = 0) :
    ∃ A B : ℂ[X], B.eval x ≠ 0 ∧
      L.comp (C c * X) * cut * A = B * (1 - C x⁻¹ * X) * L := by
  let f : ℂ[X] := 1 - C x⁻¹ * X
  let Y : ℂ[X] := C c * X
  have hcancel : ∃ A D : ℂ[X], D.eval x ≠ 0 ∧ cut * A = D * L := by
    by_cases h : cut.eval x = 0
    · obtain ⟨D, hD, hd, hr⟩ := hcut h
      obtain ⟨A, _, ha⟩ := simpleRoot_factor hL hx (hsimple x) hr
      refine ⟨A, D, hD, ?_⟩
      rw [hd, ha]
      ring
    · exact ⟨L, cut, h, rfl⟩
  have hshift : ∃ a R : ℂ[X], R.eval x ≠ 0 ∧ L.comp Y * a = R * f := by
    by_cases h : L.eval (c * x) = 0
    · obtain ⟨R, hR, hfactor⟩ := simpleRoot_factor hL (mul_ne_zero hc hx) (hsimple _) h
      have h_inv : (c * x)⁻¹ * c = x⁻¹ := by
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc, mul_one]
      have hf : (1 - C (c * x)⁻¹ * X).comp Y = f := by
        rw [sub_comp, one_comp, mul_comp, C_comp, X_comp]
        dsimp only [Y]
        rw [← mul_assoc, ← C_mul, h_inv]
      refine ⟨1, R.comp Y, ?_, ?_⟩
      · simpa only [Y, eval_comp, eval_mul, eval_C, eval_X] using hR
      · conv_lhs => rw [hfactor, mul_comp, hf, mul_one, mul_comm]
    · refine ⟨f, L.comp Y, ?_, rfl⟩
      simpa only [Y, eval_comp, eval_mul, eval_C, eval_X] using h
  obtain ⟨A, D, hD, hA⟩ := hcancel
  obtain ⟨a, R, hR, ha⟩ := hshift
  refine ⟨A * a, D * R, by rw [eval_mul]; exact mul_ne_zero hD hR, ?_⟩
  change L.comp Y * cut * (A * a) = (D * R) * f * L
  calc
    _ = (L.comp Y * a) * (cut * A) := by ring
    _ = _ := by rw [ha, hA]; ring

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local instance simplePoleProofFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance simplePoleProofGroupTopology (n : ℕ) :
    IsTopologicalGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearTopologicalGroup n

private theorem simplePole_swap_inversions :
    permutationInversions 2 (Equiv.swap (0 : Fin 2) 1) = {(0, 1)} :=
  permutationInversions_swap_adjacent rfl

set_option Elab.async false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 6500000 in
private theorem simplePole_presentations_from_cut
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n n' : ℕ} {hn : 0 < n} {hn' : 0 < n'}
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData (Shahidi.twoBlocks n n' hn hn'))
    (L : Fin 2 → Fin 2 → ℂ[X]) (e : Fin 2 → Fin 2 → ℂˣ × ℤ)
    (s : Fin 2 → ℂ)
    (hL : IsInversionPairFactors.{uF, uV} F ψ ν (Equiv.swap 0 1) π L e)
    (U : RationalFamily π (permutedBlocks (Equiv.swap 0 1) π) id
      (permutedParameter (Equiv.swap 0 1)))
    (hU : IsSelfDualUnnormalizedPresentation.{uF, uV} F ψ ν (Equiv.swap 0 1) π U)
    (g : RegularFunction F.canonicalTopologicalData (Fin 2)) (cut : ℂ[X])
    (hg : regularEval F.canonicalTopologicalData g s ≠ 0)
    (hden : ∀ t, U.denAt t = regularEval F.canonicalTopologicalData g t *
      cut.eval (spectralPoint F.canonicalTopologicalData.residueCardinality (t 0 - t 1)))
    (hsimple : ∀ y : ℂ, (L 0 1).rootMultiplicity y ≤ 1)
    (hcut : let x := spectralPoint F.canonicalTopologicalData.residueCardinality (s 0 - s 1)
      cut.eval x = 0 → ∃ D : ℂ[X], D.eval x ≠ 0 ∧
        cut = (1 - C x⁻¹ * X) * D ∧ (L 0 1).eval x = 0) :
    let σ := Equiv.swap (0 : Fin 2) 1
    ∃ P Q : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsNormalizedPresentation.{uF, uV} F ψ ν σ π P ∧ Q.IsRegularAt s ∧
        ∀ t : Fin 2 → ℂ,
          let b : ℂ := 1 - spectralPoint F.canonicalTopologicalData.residueCardinality
            ((t 0 - t 1) - (s 0 - s 1))
          P.denAt t • Q.num t = (Q.denAt t * b) • P.num t := by
  let T := F.canonicalTopologicalData
  let q := T.residueCardinality
  let σ := Equiv.swap (0 : Fin 2) 1
  let x := spectralPoint q (s 0 - s 1)
  let c := spectralPoint q 1
  let w := evalRegular T (pairUniformizer T (0 : Fin 2) 1)
  let v (t : Fin 2 → ℂ) := regularEval T w t
  have hv (t : Fin 2 → ℂ) : v t = spectralPoint q (t 0 - t 1) :=
    regularEval_pairUniformizer (T := T) 0 1 t
  have hLne : L 0 1 ≠ 0 :=
    ne_zero_of_coeff_zero_eq_one (isBlockPairLPolynomial_coeff_zero (hL (0, 1) (by
      rw [simplePole_swap_inversions]
      exact Finset.mem_singleton_self _)).1)
  obtain ⟨A, D, hD, hpoly⟩ := cancel_cut_and_shifted_polynomial (L 0 1) cut
    (spectralPoint_ne_zero T.residueCardinality_gt_one 1)
    (spectralPoint_ne_zero T.residueCardinality_gt_one (s 0 - s 1)) hLne hsimple hcut
  let U₀ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ) :=
    { U with den := g, den_ne_zero := ⟨s, hg⟩ }
  let eps := normalizingDenominatorRegular T σ (fun _ _ => 1) e
  let a := aeval w A * eps
  let b := aeval w D
  have hb : ∃ t, regularEval T b t * U₀.denAt t ≠ 0 := by
    refine ⟨s, ?_⟩
    change regularEval T (aeval w D) s * regularEval T g s ≠ 0
    rw [regularEval_aeval, ← show v s = regularEval T w s from rfl, hv]
    exact mul_ne_zero hD hg
  let hP := exists_normalizingNumerator_mul_denAt_ne_zero hL hU
  let Q := U₀.scale a b hb
  have hQden (t : Fin 2 → ℂ) : Q.denAt t = D.eval (v t) * regularEval T g t := by
    change regularEval T (aeval w D) t * regularEval T g t = _
    rw [regularEval_aeval]
  have hQnum (t : Fin 2 → ℂ) :
      Q.num t = (A.eval (v t) * regularEval T eps t) • U.num t := by
    change regularEval T (aeval w A * eps) t • U.num t = _
    rw [regularEval_mul, regularEval_aeval]
  have hnum (t : Fin 2 → ℂ) :
      normalizingNumerator T σ L t = ((L 0 1).comp (C c * X)).eval (v t) := by
    dsimp only [σ, c]
    rw [normalizingNumerator, simplePole_swap_inversions, Finset.prod_singleton, eval_comp,
      eval_mul, eval_C, eval_X, hv, ← RankinSelberg.spectralPoint_add T.residueCardinality_gt_one]
    congr 2
    ring
  have hcoeff (t : Fin 2 → ℂ) :
      normalizingDenominator T σ L e t = (L 0 1).eval (v t) * regularEval T eps t := by
    rw [hv]
    dsimp only [eps]
    rw [regularEval_normalizingDenominatorRegular]
    simp [normalizingDenominator, σ, simplePole_swap_inversions, q]
  have hlin (t : Fin 2 → ℂ) : (1 - C x⁻¹ * X).eval (v t) =
      1 - spectralPoint q ((t 0 - t 1) - (s 0 - s 1)) := by
    rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, hv]
    have hneg : spectralPoint q (-(s 0 - s 1)) = x⁻¹ := Complex.cpow_neg _ _
    rw [← hneg, ← RankinSelberg.spectralPoint_add T.residueCardinality_gt_one]
    simp only [sub_eq_add_neg]
    rfl
  refine ⟨normalizedScale L e U hP, Q, isNormalizedPresentation_normalizedScale hL hU hP, ?_, ?_⟩
  · rw [RationalFamily.IsRegularAt, hQden, hv]
    exact mul_ne_zero hD hg
  · intro t
    dsimp only
    have hscalar := congrArg (fun E : ℂ[X] => E.eval (v t)) hpoly
    simp only [eval_mul] at hscalar
    rw [normalizedScale_denAt, normalizedScale_num, hQden, hQnum, hnum, hcoeff, hden,
      ← hv t, ← hlin, smul_smul, smul_smul]
    congr 1
    calc
      _ = (((L 0 1).comp (C c * X)).eval (v t) * cut.eval (v t) * A.eval (v t)) *
          (regularEval T g t * regularEval T eps t) := by ring
      _ = _ := by rw [hscalar]; ring

set_option Elab.async false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 1500 in
/-- The poles of the normalized transposition of two square-integrable blocks
in the p-adic case of Mœglin–Waldspurger, §I.4, Lemma (i), are simple. -/
theorem discretePairSimplePole : DiscretePairSimplePoleStatement.{uF, uV} := by
  intro p _ F ψ ν n n' hn hn' π hπ Δ hΔ ρ hρ hu hhead
    Δ' hΔ' ρ' hρ' hu' hhead' s
  dsimp only
  intro hPole
  obtain ⟨hrank, htw⟩ := hPole.1
  let T := F.canonicalTopologicalData
  let B := Shahidi.twoBlocks n n' hn hn'
  let d : ∀ i : Fin 2, SquareIntegrableSegmentParameter.{uF, uV} F T (B.size i) (π i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨Δ, hΔ, ρ, hρ, hu, hhead⟩
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact ⟨Δ', hΔ', ρ', hρ', hu', hhead'⟩
  have hω (i : Fin 2) : ‖centeredSegmentUniformizerScalar (d i).segment‖ = 1 :=
    centeredSegmentUniformizerScalar_norm_eq_one (d i).segment (d i).base (d i).base_repr
      (d i).unitarizable
  have ht (i : Fin 2) : T.IsTempered (π i).representation :=
    Unramified.isTempered_of_isSquareIntegrable F T (hπ i).2.2
  have hAdm (i : Fin 2) : (π i).IsIrreducible ∧ (π i).IsAdmissible :=
    ⟨(hπ i).1, (ht i).isAdmissible⟩
  have hsi (i : Fin 2) : (π i).IsIrreducible ∧ T.IsSquareIntegrable (π i).representation :=
    ⟨(hπ i).1, (hπ i).2.2⟩
  obtain ⟨L, e, hL⟩ := inversionPairFactorsExistence.{uF, uV} p F ψ ν (n + n') B π
    hAdm (Equiv.swap 0 1)
  have h01 := (hL (0, 1) (by
    rw [simplePole_swap_inversions]
    exact Finset.mem_singleton_self _)).1
  have hsimple := discreteBlockPairLPolynomial_rootMultiplicity_le_one ψ ν π d hsi 0 1 h01
  let _ : MeasurableSpace F.Carrier := borel F.Carrier
  let _ : BorelSpace F.Carrier := ⟨rfl⟩
  let _ : ν.val.measure.IsAddHaarMeasure := ν.val.isAddHaar
  have hraw := exists_discretePairUnnormalizedCentralPresentation.{uF, uV} F ν.val.measure
    B π rfl (fun i => (d i).segment) (fun i => (d i).degree_eq)
    (fun i => (d i).head.isSegmentQuotient) hAdm hω hrank
  have hrev : (Fin.revPerm : Equiv.Perm (Fin B.length)) = Equiv.swap 0 1 := by
    change (Fin.revPerm : Equiv.Perm (Fin 2)) = Equiv.swap 0 1
    decide
  rw [hrev] at hraw
  obtain ⟨U, hU, hUden⟩ := hraw
  let cut := segmentPairCentralDenominator Δ Δ'
  let g := (parameterRegular F B (segmentOpenUniformizerRegular F B 1 Δ')) ^
    min Δ.length Δ'.length
  have hg (t : Fin 2 → ℂ) : regularEval T g t =
      segmentOpenUniformizerScalar Δ' (t 1) ^ min Δ.length Δ'.length := by
    change regularEvalHom T t
      ((parameterRegular F B (segmentOpenUniformizerRegular F B 1 Δ')) ^ _) = _
    rw [map_pow, regularEvalHom_apply]
    exact congrArg (· ^ min Δ.length Δ'.length)
      (regularEval_segmentOpenUniformizerRegular F B 1 Δ' t)
  have hden (t : Fin 2 → ℂ) : U.denAt t = regularEval T g t *
      cut.eval (spectralPoint T.residueCardinality (t 0 - t 1)) := by
    rw [hg]
    exact hUden t
  let z := s 0 - s 1
  let x := spectralPoint T.residueCardinality z
  have hcut (hz : cut.eval x = 0) : ∃ D : ℂ[X], D.eval x ≠ 0 ∧
      cut = (1 - C x⁻¹ * X) * D ∧ (L 0 1).eval x = 0 := by
    obtain ⟨j, D, hj, hD, hB⟩ :=
      segmentPairCentralDenominator_factor_of_root Δ Δ' (hω 0) (hω 1) z hz
    exact ⟨D, hD, hB, discretePairCutLPolynomial.{uF, uV} F ψ ν π d hsi 0 1
      h01 z j hj hrank htw⟩
  exact simplePole_presentations_from_cut.{uF, uV} ψ ν π L e s hL U hU g cut
    (by rw [hg]; exact pow_ne_zero _ (segmentOpenUniformizerScalar_ne_zero _ _))
    hden hsimple hcut

end Langlands.NormalizedIntertwining
