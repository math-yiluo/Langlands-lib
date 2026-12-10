import Langlands.Analysis.SeveralComplex.RankWitness
import Langlands.Covering.KazhdanPatterson.KPCompletedSphericalBridge
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatChamberGluing
import Langlands.Global.Factors.HeckeCompletedFunctionalEquation

/-! # From a selected-place continuation to the global normalized scalar -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Set Langlands.Global Langlands.GeneralLinear
open LocalFactor.Archimedean HeckeFunctionalEquation
open scoped Classical NNReal _root_.Topology

universe u

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

local notation "V" => (Fin r → ℂ)
local notation "I" w => (permutationInversions r w)

private abbrev strip (n : ℕ) (l : Fin r → ℝ) : Set V :=
  {ν | ∀ i j : Fin r, i < j → (n : ℝ) * ((l j + (ν j).re) - (l i + (ν i).re)) < 1}

private abbrev gap (n : ℕ) (p : Fin r × Fin r) (ν : V) : ℂ := n * (ν p.1 - ν p.2)

private theorem inversion_positive {w : Equiv.Perm (Fin r)} (p : I(w)) :
    p.val.1 < p.val.2 :=
  ((mem_permutationInversions_iff r w p.val).mp p.property).1

private abbrev rightChamber (n : ℕ) (l : Fin r → ℝ) (w : Equiv.Perm (Fin r)) (B : ℝ) :
    Set V :=
  {ν | ν ∈ kpEisensteinConvergenceSet l ∧ ∀ p : I(w), B < (gap n p.val ν).re}

private theorem isOpen_rightChamber (n : ℕ) (l : Fin r → ℝ) (w : Equiv.Perm (Fin r)) (B : ℝ) :
    IsOpen (rightChamber n l w B) := by
  have he : rightChamber n l w B = kpEisensteinConvergenceSet l ∩
      ⋂ p : I(w), {ν | B < (gap n p.val ν).re} := by
    ext ν
    simp
  rw [he]
  exact (isOpen_kpEisensteinConvergenceSet l).inter
    (isOpen_iInter_of_finite fun p => isOpen_lt continuous_const (by fun_prop))

private theorem rightChamber_nonempty (n : ℕ) [NeZero n]
    (l : Fin r → ℝ) (w : Equiv.Perm (Fin r)) (B : ℝ) :
    (rightChamber n l w B).Nonempty := by
  obtain ⟨ν, hν, hregular⟩ :=
    exists_mem_kpEisensteinConvergenceSet_isKPRegularParameter l (max B 0)
  have hdiff : ∀ (d : ℕ) (i j : Fin r), j.val = i.val + d + 1 →
      max B 0 < (ν i).re - (ν j).re := by
    intro d
    induction d with
    | zero =>
      intro i j hij
      exact hregular i j (by omega)
    | succ d ih =>
      intro i j hij
      let k : Fin r := ⟨i.val + 1, by omega⟩
      have h₁ := hregular i k rfl
      have h₂ := ih k j (by dsimp [k]; omega)
      linarith [le_max_right B 0]
  refine ⟨ν, hν, fun p => ?_⟩
  have hp := Fin.lt_def.mp (inversion_positive p)
  have h := hdiff (p.val.2.val - p.val.1.val - 1) p.val.1 p.val.2 (by omega)
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hpos : 0 < (ν p.val.1).re - (ν p.val.2).re := (le_max_right B 0).trans_lt h
  simp only [gap, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
    sub_zero, Complex.sub_re]
  exact ((le_max_left B 0).trans_lt h).trans_le (le_mul_of_one_le_left hpos.le hn)

private theorem exists_eventually_root_predicate (n : ℕ) [NeZero n] {w : Equiv.Perm (Fin r)}
    {U : Set V} (hU : IsOpen U) (hne : U.Nonempty) (P : ↥(I(w)) → ℂ → Prop)
    (hP : ∀ p, ∀ᶠ z in codiscrete ℂ, P p z) :
    ∃ ν ∈ U, ∀ᶠ η in 𝓝 ν, η ∈ U ∧ ∀ p, P p (gap n p.val η) := by
  let T : Set V := {ν | ∀ p, P p (gap n p.val ν)}
  have hT : Dense T := by
    intro ν
    let v := NormalizedConstantTerm.genericDirection r
    have ht : Tendsto (fun t : ℂ => ν + t • v) (𝓝[≠] (0 : ℂ)) (𝓝 ν) := by
      have hc : Continuous fun t : ℂ => ν + t • v := by fun_prop
      simpa only [zero_smul, add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht (Filter.eventually_all.2 fun p => ?_)
    have hv := NormalizedConstantTerm.genericDirection_sub_ne_zero n (NeZero.ne n)
      (inversion_positive p).ne
    have hmap := NormalizedConstantTerm.tendsto_add_mul_nhdsNE (gap n p.val ν) _ hv
    simpa only [gap, NormalizedConstantTerm.root_add_smul] using
      hmap.eventually ((hP p).filter_mono (nhdsNE_le_codiscrete _))
  obtain ⟨ν, hνT, hνU⟩ := hT.exists_mem_open hU hne
  have hνU' : ∀ᶠ η in 𝓝 ν, η ∈ U := hU.mem_nhds hνU
  refine ⟨ν, hνU, hνU'.and (Filter.eventually_all.2 fun p => ?_)⟩
  have ho : IsOpen {z | P p z} := (mem_codiscrete'.mp (hP p)).1
  exact ((by fun_prop : Continuous (gap n p.val)).tendsto ν).eventually (ho.mem_nhds (hνT p))

/-- Holomorphic continuation of the selected-place integral times the products of reciprocal
local factors at the selected finite places and at all infinite places. The comparison with
the ordinary integral is given on a sufficiently far right part of the dominant chamber. -/
def HasKPSelectedSphericalContinuation (n : ℕ) (l : Fin r → ℝ) (w : Equiv.Perm (Fin r))
    (χ : Fin r → Fin r → HeckeCharacter K) (S : Finset (FinitePlace K)) (Jsel : V → ℂ) : Prop :=
  ∀ (dR : ↥(I(w)) → {v : InfinitePlace K // v.IsReal} → RealCharacterData)
    (dC : ↥(I(w)) → {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData),
    (∀ p v, IsRealCharacterPresentation v.2 ((χ p.val.1 p.val.2).infiniteComponent v.1)
      (dR p v)) →
    (∀ p v, IsComplexCharacterPresentation v.2 ((χ p.val.1 p.val.2).infiniteComponent v.1)
      (dC p v)) →
    ∃ (B : ℝ) (H : V → ℂ), DifferentiableOn ℂ H (strip n l) ∧
      ∀ ν ∈ kpEisensteinConvergenceSet l, (∀ p : I(w), B < (gap n p.val ν).re) →
        H ν = (∏ p : I(w), kpSphericalComplementDenominator (χ p.val.1 p.val.2)
          (dR p) (dC p) S (gap n p.val ν)) * Jsel ν

/-- The selected-place continuation and the partial Euler factorization give normalized
continuation of the full scalar intertwining integral. -/
theorem kpNormalizedFlatContinuation_of_selectedPlaces (n : ℕ) [NeZero n]
    (l : Fin r → ℝ) (w : Equiv.Perm (Fin r)) {χ : Fin r → Fin r → HeckeCharacter K}
    {Λ Λ' : Fin r → Fin r → ℂ → ℂ}
    (hχ : ∀ i j, i < j → ∀ x : Ideles K,
      ‖((χ i j).onIdeles x : ℂ)‖ = ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^
        ((n : ℝ) * (l i - l j)))
    (hΛ : ∀ i j, i < j → (χ i j).IsCompletedLFunction (Λ i j))
    (hΛ' : ∀ i j, i < j → (χ i j)⁻¹.IsCompletedLFunction (Λ' i j))
    {B : ℝ} {S : Finset (FinitePlace K)} {J Jsel : V → ℂ}
    (hJ : DifferentiableOn ℂ J (kpEisensteinConvergenceSet l))
    (hfactor : ∀ ν ∈ kpEisensteinConvergenceSet l, (∀ p : I(w), B < (gap n p.val ν).re) →
      J ν = (∏ p : I(w), kpPartialSphericalFactor (χ p.val.1 p.val.2) S (gap n p.val ν)) *
        Jsel ν)
    (hsel : HasKPSelectedSphericalContinuation n l w χ S Jsel) :
    HasKPNormalizedFlatIntertwiningContinuation n l w Λ Λ' J := by
  have hcom (p : I(w)) := exists_kpPartialSphericalFactor_completion
    (hΛ _ _ (inversion_positive p)) (hχ _ _ (inversion_positive p))
  choose dR dC Bp hdR hdC hne hcomp using hcom
  have hreflection (p : I(w)) := (hΛ _ _ (inversion_positive p)).exists_functionalEquation
    (hΛ' _ _ (inversion_positive p))
  choose E hEd hEnz hFE using hreflection
  let D (p : I(w)) := kpSphericalComplementDenominator (χ p.val.1 p.val.2) (dR p) (dC p) S
  obtain ⟨Bsel, H, hH, hHeq⟩ := hsel dR dC hdR hdC
  let C (ν : V) : ℂ := ∏ p : I(w), E p (gap n p.val ν) / D p (gap n p.val ν + 1)
  have hC : DifferentiableOn ℂ C (strip n l) := by
    refine Langlands.Analysis.SeveralComplex.differentiableOn_finset_prod_apply Finset.univ
      fun p _ => ?_
    have hD : Differentiable ℂ (D p) := differentiable_kpSphericalComplementDenominator _ _ _ _
    have hg : Differentiable ℂ (gap n p.val) := by fun_prop
    have hnum : Differentiable ℂ (fun ν : V => E p (gap n p.val ν)) := (hEd p).comp hg
    have hden : Differentiable ℂ (fun ν : V => D p (gap n p.val ν + 1)) :=
      hD.comp (hg.add_const 1)
    have hz (ν : V) (hν : ν ∈ strip n l) : D p (gap n p.val ν + 1) ≠ 0 := by
      apply hne p S
      have h := hν p.val.1 p.val.2 (inversion_positive p)
      simp only [gap, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.natCast_re,
        Complex.natCast_im, zero_mul, sub_zero, Complex.sub_re]
      linarith
    simp only [div_eq_mul_inv]
    exact hnum.differentiableOn.mul (hden.differentiableOn.inv hz)
  refine kpNormalizedFlatChamberGluing n l w Λ Λ' J (fun ν => C ν * H ν)
    (fun p hp => (hΛ _ _ (inversion_positive ⟨p, hp⟩)).1)
    (fun p hp => (hΛ' _ _ (inversion_positive ⟨p, hp⟩)).1) hJ (hC.mul hH) ?_
  let B₀ : ℝ := max (max B Bsel) (∑ p : I(w), |Bp p|)
  have hB (p : I(w)) : Bp p ≤ B₀ :=
    ((le_abs_self _).trans (Finset.single_le_sum (fun p _ => abs_nonneg (Bp p))
      (Finset.mem_univ p))).trans (le_max_right _ _)
  obtain ⟨ν₀, hν₀, hnear⟩ := exists_eventually_root_predicate n (isOpen_rightChamber n l w B₀)
    (rightChamber_nonempty n l w B₀) (fun p z => Λ p.val.1 p.val.2 z =
      E p z * Λ' p.val.1 p.val.2 (1 - z)) hFE
  refine ⟨ν₀, hν₀.1, ?_⟩
  filter_upwards [hnear] with ν hν
  obtain ⟨hν, hfe⟩ := hν
  have hprodAttach (f : Fin r × Fin r → ℂ) :
      (∏ p ∈ I(w), f p) = ∏ p : I(w), f p.val := (Finset.prod_attach _ _).symm
  rw [hprodAttach, hprodAttach, hfactor ν hν.1 fun p =>
    ((le_max_left B Bsel).trans (le_max_left _ _)).trans_lt (hν.2 p)]
  let z (p : I(w)) := gap n p.val ν
  have hroot (p : I(w)) :
      Λ p.val.1 p.val.2 (1 + z p) * kpPartialSphericalFactor (χ p.val.1 p.val.2) S (z p) =
        Λ' p.val.1 p.val.2 (1 - z p) * (E p (z p) / D p (z p + 1)) * D p (z p) := by
    rw [add_comm 1 (z p), (hcomp p S _ ((hB p).trans_lt (hν.2 p))).2, hfe p]
    change (E p (z p) * Λ' p.val.1 p.val.2 (1 - z p)) * (D p (z p) / D p (z p + 1)) = _
    simp only [div_eq_mul_inv]
    ring
  have hprod :
      (∏ p : I(w), Λ p.val.1 p.val.2 (1 + z p)) *
          (∏ p : I(w), kpPartialSphericalFactor (χ p.val.1 p.val.2) S (z p)) =
        ((∏ p : I(w), Λ' p.val.1 p.val.2 (1 - z p)) * C ν) *
          (∏ p : I(w), D p (z p)) := by
    rw [← Finset.prod_mul_distrib]
    conv_lhs =>
      arg 2
      ext p
      rw [hroot p]
    simp only [C, z, Finset.prod_mul_distrib]
  rw [hHeq ν hν.1 fun p => ((le_max_right B Bsel).trans (le_max_left _ _)).trans_lt (hν.2 p)]
  rw [← mul_assoc]
  change ((∏ p : I(w), Λ p.val.1 p.val.2 (1 + z p)) *
    (∏ p : I(w), kpPartialSphericalFactor (χ p.val.1 p.val.2) S (z p))) * Jsel ν =
    _ * (C ν * ((∏ p : I(w), D p (z p)) * Jsel ν))
  rw [hprod]
  simp only [mul_assoc, z, gap]

end Langlands.KazhdanPatterson
