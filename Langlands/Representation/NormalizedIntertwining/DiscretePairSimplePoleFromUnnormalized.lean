import Langlands.Representation.NormalizedIntertwining.DiscretePairNormalizingPolynomial
import Langlands.Representation.NormalizedIntertwining.DiscretePairPoleReduction
import Langlands.Representation.NormalizedIntertwining.HolomorphyOnInversions
import Langlands.Representation.NormalizedIntertwining.PairFactorExistenceProof

/-! # Simple poles from a denominator for the unnormalized operator -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis RankinSelberg Classification
open _root_.Polynomial

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local instance discretePairLocalTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology

local instance discretePairLocalGLTopology (n : ℕ) :
    IsTopologicalGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearTopologicalGroup n

/-- Local clearing of the unnormalized transposition by the reciprocal Rankin–Selberg
factor. The presentation's denominator is the prescribed polynomial times a function
whose value at `s` is nonzero. -/
def IsDiscretePairUnnormalizedLClearedAt
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n n' : ℕ} {hn : 0 < n} {hn' : 0 < n'}
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData (Shahidi.twoBlocks n n' hn hn'))
    (L : ℂ[X]) (s : Fin 2 → ℂ) : Prop :=
  let T := F.canonicalTopologicalData
  let σ := Equiv.swap (0 : Fin 2) 1
  ∃ (U : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (D : RegularFunction T (Fin 2)),
    IsSelfDualUnnormalizedPresentation F ψ ν σ π U ∧ regularEval T D s ≠ 0 ∧
      ∀ t, U.denAt t = L.eval (spectralPoint T.residueCardinality (t 0 - t 1)) *
        regularEval T D t

/-- Local Rankin–Selberg denominator bound for unnormalized transpositions of
irreducible square-integrable blocks. -/
def DiscretePairUnnormalizedLClearingStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (n n' : ℕ) (hn : 0 < n) (hn' : 0 < n')
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData (Shahidi.twoBlocks n n' hn hn')),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ IsUnitarizable (π i).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (π i).representation) →
    ∀ (L : ℂ[X]), IsBlockPairLPolynomial.{uF, uV} F ψ ν (π 0) (contragredientBlock π 1) L →
      ∀ s, IsDiscretePairUnnormalizedLClearedAt ψ ν π L s

private theorem swap_inversions :
    permutationInversions 2 (Equiv.swap (0 : Fin 2) 1) = {(0, 1)} :=
  permutationInversions_swap_adjacent rfl

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2000000 in
private theorem simplePole_presentations_of_unnormalizedLClearing
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n n' : ℕ} {hn : 0 < n} {hn' : 0 < n'}
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData (Shahidi.twoBlocks n n' hn hn'))
    (L : Fin 2 → Fin 2 → ℂ[X]) (e : Fin 2 → Fin 2 → ℂˣ × ℤ)
    (s : Fin 2 → ℂ)
    (hL : IsInversionPairFactors.{uF, uV} F ψ ν (Equiv.swap 0 1) π L e)
    (hU : IsDiscretePairUnnormalizedLClearedAt ψ ν π (L 0 1) s)
    (hsimple : ∀ x : ℂ, (L 0 1).rootMultiplicity x ≤ 1) :
    let σ := Equiv.swap (0 : Fin 2) 1
    ∃ P Q : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsNormalizedPresentation F ψ ν σ π P ∧ Q.IsRegularAt s ∧
        ∀ t : Fin 2 → ℂ,
          let c : ℂ := 1 - spectralPoint F.canonicalTopologicalData.residueCardinality
            ((t 0 - t 1) - (s 0 - s 1))
          P.denAt t • Q.num t = (Q.denAt t * c) • P.num t := by
  classical
  let T := F.canonicalTopologicalData
  let q := T.residueCardinality
  let σ := Equiv.swap (0 : Fin 2) 1
  let Rg := RegularFunction T (Fin 2)
  obtain ⟨U, D, hU, hD, hden⟩ := hU
  have hL₀ : (L 0 1).coeff 0 = 1 :=
    isBlockPairLPolynomial_coeff_zero (hL (0, 1) (by
      rw [swap_inversions]
      exact Finset.mem_singleton_self _)).1
  have hLne : L 0 1 ≠ 0 := ne_zero_of_coeff_zero_eq_one hL₀
  let x : Rg := algebraMap ℂ Rg (spectralPoint q 1) *
    evalRegular T (pairUniformizer T 0 1)
  let x₀ := regularEval T x s
  let uniformizer : Rg := 1 - algebraMap ℂ Rg x₀⁻¹ * x
  have hx (t : Fin 2 → ℂ) :
      regularEval T x t = spectralPoint q (1 + t 0 - t 1) := by
    dsimp only [x]
    rw [regularEval_mul, regularEval_algebraMap, regularEval_pairUniformizer,
      ← spectralPoint_add, add_sub_assoc]
  have hx₀ : x₀ ≠ 0 := by
    dsimp only [x₀]
    rw [hx]
    exact spectralPoint_ne_zero T.residueCardinality_gt_one _
  have huni (t : Fin 2 → ℂ) :
      regularEval T uniformizer t =
        1 - spectralPoint q ((t 0 - t 1) - (s 0 - s 1)) := by
    change regularEvalHom T t uniformizer = _
    simp only [uniformizer, map_sub, map_one, map_mul, regularEvalHom_apply, hx]
    rw [show regularEval T (algebraMap ℂ Rg x₀⁻¹) t = x₀⁻¹ from
      regularEval_algebraMap _ _]
    have hneg : spectralPoint q (-(1 + s 0 - s 1)) = x₀⁻¹ := by
      dsimp only [x₀]
      rw [hx]
      exact Complex.cpow_neg _ _
    rw [← hneg, ← RankinSelberg.spectralPoint_add T.residueCardinality_gt_one]
    congr 2
    ring
  have hfactor :
      ∃ (R : ℂ[X]) (a : Rg), R.eval x₀ ≠ 0 ∧
        ∀ t, (L 0 1).eval (regularEval T x t) * regularEval T a t =
          R.eval (regularEval T x t) * regularEval T uniformizer t := by
    by_cases hr : (L 0 1).eval x₀ = 0
    · have hmult : (L 0 1).rootMultiplicity x₀ = 1 :=
        le_antisymm (hsimple x₀) ((rootMultiplicity_pos hLne).2 hr)
      obtain ⟨R, hR, hRne⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (L 0 1) hLne x₀
      rw [hmult, pow_one] at hR
      refine ⟨R, algebraMap ℂ Rg (-x₀⁻¹), fun h => hRne (dvd_iff_isRoot.2 h), fun t => ?_⟩
      rw [hR, eval_mul, eval_sub, eval_X, eval_C, regularEval_algebraMap]
      change (_ - x₀) * _ * _ =
        _ * regularEvalHom T t uniformizer
      simp only [uniformizer, map_sub, map_one, map_mul, regularEvalHom_apply]
      rw [show regularEval T (algebraMap ℂ Rg x₀⁻¹) t = x₀⁻¹ from
        regularEval_algebraMap _ _]
      linear_combination R.eval (regularEval T x t) * (inv_mul_cancel₀ hx₀)
    · exact ⟨L 0 1, uniformizer, hr, fun _ => rfl⟩
  obtain ⟨R, a, hR, ha⟩ := hfactor
  let A : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ) :=
    { U with den := D, den_ne_zero := ⟨s, hD⟩ }
  let eps : Rg := normalizingDenominatorRegular T σ (fun _ _ => 1) e
  let b : Rg := aeval x R
  have hb : ∃ t, regularEval T b t * A.denAt t ≠ 0 := by
    refine ⟨s, ?_⟩
    change regularEval T (aeval x R) s * regularEval T D s ≠ 0
    rw [regularEval_aeval]
    exact mul_ne_zero hR hD
  let hP := exists_normalizingNumerator_mul_denAt_ne_zero hL hU
  let Q := A.scale (a * eps) b hb
  have hQden (t : Fin 2 → ℂ) :
      Q.denAt t = R.eval (regularEval T x t) * regularEval T D t := by
    change regularEval T (aeval x R) t * regularEval T D t = _
    rw [regularEval_aeval]
  have hQnum (t : Fin 2 → ℂ) :
      Q.num t = (regularEval T a t * regularEval T eps t) • U.num t := by
    change regularEval T (a * eps) t • U.num t = _
    rw [regularEval_mul]
  refine ⟨normalizedScale L e U hP, Q, isNormalizedPresentation_normalizedScale hL hU hP,
    ?_, ?_⟩
  · rw [RationalFamily.IsRegularAt, hQden]
    exact mul_ne_zero hR hD
  · intro t
    dsimp only
    have hnum :
        normalizingNumerator T σ L t = (L 0 1).eval (regularEval T x t) := by
      dsimp only [σ]
      rw [normalizingNumerator, swap_inversions, Finset.prod_singleton, hx]
    have hcoeff :
        normalizingDenominator T σ L e t =
          (L 0 1).eval (spectralPoint q (t 0 - t 1)) * regularEval T eps t := by
      dsimp only [eps]
      rw [regularEval_normalizingDenominatorRegular]
      simp [normalizingDenominator, σ, swap_inversions, q]
    rw [normalizedScale_denAt, normalizedScale_num, hQden, hQnum, hnum, hcoeff, hden,
      ← huni, smul_smul, smul_smul]
    congr 1
    calc
      _ = ((L 0 1).eval (regularEval T x t) * regularEval T a t) *
          ((L 0 1).eval (spectralPoint q (t 0 - t 1)) *
            regularEval T D t * regularEval T eps t) := by ring
      _ = _ := by
        rw [ha]
        ring

/-- The local unnormalized denominator bound implies simplicity in MW §I.4 (i). -/
def DiscretePairSimplePoleFromUnnormalizedStatement : Prop :=
  DiscretePairUnnormalizedLClearingStatement.{uF, uV} →
    DiscretePairSimplePoleStatement.{uF, uV}

theorem discretePairSimplePoleFromUnnormalized :
    DiscretePairSimplePoleFromUnnormalizedStatement.{uF, uV} := by
  intro hraw p _ F ψ ν n n' hn hn' π hπ Δ hΔ ρ hρ hu hhead
    Δ' hΔ' ρ' hρ' hu' hhead' s
  dsimp only
  intro _
  let T := F.canonicalTopologicalData
  let B := Shahidi.twoBlocks n n' hn hn'
  let d : ∀ i : Fin 2, SquareIntegrableSegmentParameter.{uF, uV} F T (B.size i) (π i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨Δ, hΔ, ρ, hρ, hu, hhead⟩
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact ⟨Δ', hΔ', ρ', hρ', hu', hhead'⟩
  have ht (i : Fin 2) : T.IsTempered (π i).representation :=
    Unramified.isTempered_of_isSquareIntegrable F T (hπ i).2.2
  obtain ⟨L, e, hL⟩ := inversionPairFactorsExistence.{uF, uV} p F ψ ν (n + n') B π
    (fun i => ⟨(hπ i).1, (ht i).isAdmissible⟩) (Equiv.swap 0 1)
  have h01 := (hL (0, 1) (by
    rw [swap_inversions]
    exact Finset.mem_singleton_self _)).1
  have hsimple := discreteBlockPairLPolynomial_rootMultiplicity_le_one ψ ν π d
    (fun i => ⟨(hπ i).1, (hπ i).2.2⟩) 0 1 h01
  exact simplePole_presentations_of_unnormalizedLClearing ψ ν π L e s hL
    (hraw p F ψ ν n n' hn hn' π hπ (L 0 1) h01 s) hsimple

end Langlands.NormalizedIntertwining
