import Langlands.Representation.Archimedean.ComplexDominanceCut
import Langlands.Representation.Archimedean.ComplexDominanceCentral
import Langlands.Representation.Archimedean.ComplexDominanceTransfer
import Langlands.Representation.Archimedean.RealLanglandsDominanceCombinatorics
import Langlands.Representation.Archimedean.RealLanglandsDominanceBound
import Langlands.Representation.Archimedean.ComplexBlockLanglandsQuotient
import Langlands.Representation.Archimedean.ComplexBlockChartIntegralProof
import Langlands.Representation.Archimedean.ComplexBlockParabolicIntegrationProof

/-! # Weak Langlands dominance for complex standard modules -/

noncomputable section

open MeasureTheory Filter Topology Matrix Finset
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff TensorProduct

namespace Langlands.Archimedean.ComplexDominance

open Langlands.LocalFactor.Archimedean ComplexGramFormula ComplexPermutation ComplexDuality
  ComplexPartialJacquet ComplexBlockLimitSum ComplexBlockLimit ComplexBlockParabolic
  ComplexStandardHomTransposeProof RealLanglandsDominance
open ComplexReverseBlockRecursion (coeff)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {ds es : List ComplexCharacterData}

/-- View a submodule of compact-finite vectors as a space of functions. -/
abbrev functionSubspace (W : Submodule ℂ (KF n ds)) :
    Submodule ℂ (Langlands.GeneralLinear n ℂ → ℂ) :=
  W.map (Submodule.subtype _)

theorem functionSubspace_le (W : Submodule ℂ (KF n ds)) : functionSubspace W ≤ KF n ds := by
  rintro _ ⟨x, _, rfl⟩
  exact x.2

theorem functionSubspace_rightTranslation {W : Submodule ℂ (KF n ds)}
    (hW : IsGKSubmodule (complexStandardRep n ds) (complexStandardLie n ds) W) :
    ∀ κ ∈ unitaryCompact ℂ n, ∀ w ∈ functionSubspace W,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n ℂ) κ w ∈ functionSubspace W := by
  rintro κ hκ _ ⟨w, hw, rfl⟩
  let k := toUnitary (⟨κ, hκ⟩ : unitaryCompact ℂ n)
  refine ⟨complexStandardRep n ds k w, hW.1 k w hw, ?_⟩
  funext g
  change ((complexStandardRep n ds k w : KF n ds) : Langlands.GeneralLinear n ℂ → ℂ) g =
    w.val (g * κ)
  rw [complexStandardRep_apply_apply, toUnits_toUnitary]

theorem functionSubspace_rightDerivative {W : Submodule ℂ (KF n ds)}
    (hW : IsGKSubmodule (complexStandardRep n ds) (complexStandardLie n ds) W) :
    ∀ (X : Matrix (Fin n) (Fin n) ℂ), ∀ w ∈ functionSubspace W,
      rightDerivative (matrixModel ℂ n) X w ∈ functionSubspace W := by
  rintro X _ ⟨w, hw, rfl⟩
  refine ⟨complexStandardLie n ds (1 ⊗ₜ X) w, hW.2 _ w hw, ?_⟩
  exact principalSeriesLie_one_tmul_apply_coe ℂ n (complexPositionCharacter ds) X w

theorem annihilator_functionSubspace_ne_bot {W : Submodule ℂ (KF n ds)}
    (hW : IsGKSubmodule (complexStandardRep n ds) (complexStandardLie n ds) W)
    (hWtop : W ≠ ⊤) :
    ComplexJacquetKernel.annihilator (complexPositionCharacter ds)
      (functionSubspace W) (functionSubspace_le W) ≠ ⊥ := by
  obtain ⟨w, hw⟩ : ∃ w, w ∉ W := by
    by_contra! h
    exact hWtop (eq_top_iff.mpr fun w _ => h w)
  refine ComplexJacquetKernel.annihilator_ne_bot (ComplexStrictLanglandsQuotient.isPhasePower ds)
    (functionSubspace W) (functionSubspace_le W) (functionSubspace_rightTranslation hW) w.2 ?_
  rintro ⟨w', hw', heq⟩
  exact hw ((Subtype.ext heq : w' = w) ▸ hw')

theorem exists_mem_apply_one_ne_zero {χ : ℕ → ℂˣ → ℂ}
    {U : Submodule ℂ (Langlands.GeneralLinear n ℂ → ℂ)}
    (hU : U ≤ kFiniteFunctions (principalSeries ℂ n χ) (unitaryCompact ℂ n))
    (hUK : ∀ κ ∈ unitaryCompact ℂ n, ∀ u ∈ U,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n ℂ) κ u ∈ U)
    (hU0 : U ≠ ⊥) : ∃ u ∈ U, u 1 ≠ 0 := by
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
  obtain ⟨κ, hκ, hκ0⟩ : ∃ κ ∈ unitaryCompact ℂ n, u κ ≠ 0 := by
    by_contra! hn
    exact hu0 (eq_zero_of_mem_principalSeries_of_eqOn (hU huU).1 hn)
  refine ⟨_, hUK κ hκ u huU, ?_⟩
  change u (1 * κ) ≠ 0
  simpa only [one_mul] using hκ0

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V}
  {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V}

theorem ker_stable {p : KF n es →ₗ[ℂ] V} (hp : IsComplexStandardIntertwining n ρ π es p) :
    IsGKSubmodule (complexStandardRep n es) (complexStandardLie n es) (LinearMap.ker p) := by
  constructor
  · intro κ x hx
    rw [LinearMap.mem_ker, hp.map_complexStandardRep, LinearMap.mem_ker.mp hx, map_zero]
  · intro X x hx
    rw [LinearMap.mem_ker, hp.map_complexStandardLie, LinearMap.mem_ker.mp hx, map_zero]

theorem ker_ne_top {p : KF n es →ₗ[ℂ] V} (hp0 : p ≠ 0) : LinearMap.ker p ≠ ⊤ := by
  intro h
  apply hp0
  ext x
  exact LinearMap.mem_ker.mp (h.symm ▸ Submodule.mem_top)

private theorem tailPower_le_of_coeff_eq {a k : ℕ} {χ ψ : ℕ → ℂˣ → ℂ} {e d : ℕ → ℂ}
    (hT1 : ComplexBlockChartIntegrableStatement) (hT3 : ComplexBlockParabolicIntegrationStatement)
    (hχ : IsPhasePower χ e) (hψ : IsPhasePower ψ d)
    (he : ∀ l < a + k, (e (l + 1)).re ≤ (e l).re)
    (hd : ∀ l < a + k, (d (l + 1)).re ≤ (d l).re)
    (hgap : ∀ l, l + 1 = a → (e (l + 1)).re < (e l).re)
    {u h v w : Langlands.GeneralLinear (a + (k + 1)) ℂ → ℂ}
    (hu : u ∈ principalSeries ℂ (a + (k + 1)) (dualChar χ))
    (hh : h ∈ principalSeries ℂ (a + (k + 1)) χ)
    (hv : v ∈ principalSeries ℂ (a + (k + 1)) (dualChar ψ))
    (hw : w ∈ principalSeries ℂ (a + (k + 1)) ψ)
    (h0 : blockTerm (a := a) (k := k) u h ≠ 0)
    (hcoeff : ∀ g, coeff u h g = coeff v w g) :
    tailPower a k e ≤ tailPower a k d := by
  obtain ⟨c, hc, hfactor⟩ := exists_coefficient_factor (a := a) (k := k) hT3
  have hnorm (s : ℝ) (hs : 0 < s) :
      s ^ tailPower a k e * ‖tripleΦ (a := a) (k := k) u h s‖ =
        s ^ tailPower a k d * ‖tripleΦ (a := a) (k := k) v w s‖ := by
    have h := congrArg norm (hcoeff (dTail (a := a) (k := k + 1) (positiveUnit s hs)))
    rw [hfactor hχ hu hh hs, hfactor hψ hv hw hs] at h
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, norm_tailScalar hχ hs,
      norm_tailScalar hψ hs] at h
    exact mul_left_cancel₀ hc.ne' h
  let ε := ‖blockTerm (a := a) (k := k) u h‖ / 2
  have hε : 0 < ε := half_pos (norm_pos_iff.mpr h0)
  have hlim := tendsto_tripleΦ_of_gap (a := a) (k := k) hT1 hχ he hgap hu hh
  have hlower : ∀ᶠ m : ℕ in atTop, ε < ‖tripleΦ (a := a) (k := k) u h ((m : ℝ) + 1)‖ :=
    hlim.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr h0)))
  have hδ (δ : ℝ) (hδ : 0 < δ) :
      tailPower a k e ≤ tailPower a k d + 2 * (a : ℝ) * (a : ℝ) * δ := by
    obtain ⟨C, hC⟩ := norm_tripleΦ_le_rpow (a := a) (k := k) hT1 hψ hd hv hw hδ
    refine le_of_eventually_rpow (B := C) hε ?_
    filter_upwards [hlower] with m hm
    let s := (m : ℝ) + 1
    have hs : 1 ≤ s := le_add_of_nonneg_left (Nat.cast_nonneg m)
    have hs' : 0 < s := zero_lt_one.trans_le hs
    change ε * s ^ tailPower a k e ≤ C * s ^ (tailPower a k d + 2 * (a : ℝ) * (a : ℝ) * δ)
    calc
      _ ≤ s ^ tailPower a k e * ‖tripleΦ (a := a) (k := k) u h s‖ := by
        rw [mul_comm ε]
        exact mul_le_mul_of_nonneg_left hm.le (Real.rpow_nonneg hs'.le _)
      _ = s ^ tailPower a k d * ‖tripleΦ (a := a) (k := k) v w s‖ := hnorm s hs'
      _ ≤ s ^ tailPower a k d * (C * s ^ (2 * (a : ℝ) * (a : ℝ) * δ)) :=
        mul_le_mul_of_nonneg_left (hC s hs) (Real.rpow_nonneg hs'.le _)
      _ = _ := by rw [Real.rpow_add hs']; ac_rfl
  have hlimδ : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h := ((hlimδ.const_mul (2 * (a : ℝ) * (a : ℝ))).const_add (tailPower a k d))
  rw [mul_zero, add_zero] at h
  apply ge_of_tendsto' h
  intro m
  exact hδ _ (one_div_pos.mpr (by positivity))

private theorem prefix_le_of_tailPower_le {a k : ℕ} {e d : ℕ → ℂ}
    (htot : ∑ l ∈ range (a + (k + 1)), (e l).re = ∑ l ∈ range (a + (k + 1)), (d l).re)
    (hle : tailPower a k e ≤ tailPower a k d) :
    ∑ l ∈ range a, (e l).re ≤ ∑ l ∈ range a, (d l).re := by
  have hsplit (f : ℕ → ℝ) : ∑ l ∈ range (a + (k + 1)), f l =
      (∑ l ∈ range a, f l) + ∑ j : Fin (k + 1), f (a + j) := by
    rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_add]
    simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.sum_univ_eq_sum_range f a]
  rw [hsplit (fun l => (e l).re), hsplit (fun l => (d l).re)] at htot
  have hpower (f : ℕ → ℂ) :
      tailPower a k f =
        (∑ j : Fin (k + 1), 2 * ((((a + (k + 1) : ℕ) : ℝ) - 1) / 2 -
          ((a + (j : ℕ) : ℕ) : ℝ))) - 2 * ∑ j : Fin (k + 1), (f (a + j)).re := by
    unfold tailPower
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [normExponent, Complex.neg_re]; ring
  rw [hpower e, hpower d] at hle
  linarith

theorem exponent_getD (xs : List ComplexCharacterData) (l : ℕ) :
    (xs.map fun x => x.exponent.re).getD l 0 = (complexPositionExponent xs l).re := by
  induction xs generalizing l with
  | nil => simp [complexPositionExponent]
  | cons x xs ih =>
    cases l with
    | zero => rfl
    | succ l => exact ih l

theorem sum_take_exponent (xs : List ComplexCharacterData) (l : ℕ) :
    ((xs.map fun x => x.exponent.re).take l).sum =
      ∑ j ∈ range l, (complexPositionExponent xs j).re := by
  rw [sum_take_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => exponent_getD xs j

private theorem ordered_exponents {xs : List ComplexCharacterData}
    (hn : xs.length = n) (hxs : IsComplexLanglandsOrdered xs) :
    ∀ i j : ℕ, i ≤ j → j < n →
      (complexPositionExponent xs j).re ≤ (complexPositionExponent xs i).re := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ j _ ih =>
    intro hj
    exact (ComplexBlockLanglandsQuotient.exponent_ordered hxs j
      (hn.symm ▸ hj)).trans (ih (Nat.lt_of_succ_lt hj))

/-- The weak inequalities for all prefix sums, obtained from the strict cuts in the quotient's
Langlands parameter and concavity on the intervening intervals. -/
theorem prefix_le {W : Submodule ℂ (KF n ds)}
    (hds : ds.length = n) (hes : es.length = n)
    (hD : IsComplexLanglandsOrdered ds) (hE : IsComplexLanglandsOrdered es)
    (hirr : IsIrreducibleGKModule ρ π)
    (hW : IsGKSubmodule (complexStandardRep n ds) (complexStandardLie n ds) W)
    {q : W →ₗ[ℂ] V} (hq : IsGKSubquotientMap ρ π hW q)
    {p : KF n es →ₗ[ℂ] V} (hp : IsComplexStandardIntertwining n ρ π es p) (hp0 : p ≠ 0) :
    ∀ l : ℕ, ((es.map fun d => d.exponent.re).take l).sum ≤
      ((ds.map fun d => d.exponent.re).take l).sum := by
  have htot := sum_exponents_eq hds hes hW hq hp hp0
  have htot' : ∑ l ∈ range n, (complexPositionExponent es l).re =
      ∑ l ∈ range n, (complexPositionExponent ds l).re := by
    rw [← sum_take_exponent, ← sum_take_exponent]
    simpa [List.take_of_length_le, hds, hes] using htot
  have hpS := surjective_of_isComplexStandardIntertwining n hirr hp hp0
  have hker := ker_stable hp
  let P := functionSubspace (LinearMap.ker p)
  let χ := complexPositionCharacter es
  let ψ := complexPositionCharacter ds
  let e := complexPositionExponent es
  let d := complexPositionExponent ds
  let U := ComplexJacquetKernel.annihilator χ P (functionSubspace_le (LinearMap.ker p))
  have hUK := ComplexJacquetKernel.annihilator_rightTranslation P
    (functionSubspace_le (LinearMap.ker p)) (functionSubspace_rightTranslation hker)
  have hU0 : U ≠ ⊥ := annihilator_functionSubspace_ne_bot hker (ker_ne_top hp0)
  obtain ⟨z, hz, hz1⟩ := exists_mem_apply_one_ne_zero
    (ComplexJacquetKernel.annihilator_le P (functionSubspace_le (LinearMap.ker p))) hUK hU0
  let u : DualSpace n es := ⟨z, hz.1⟩
  have hAnn : ∀ x ∈ LinearMap.ker p, pairing es u x = 0 := fun x hx =>
    hz.2 x.val ⟨x, hx, rfl⟩
  obtain ⟨v, hTransfer⟩ := exists_transfer hW hq hp hpS u hAnn
  have hχ : IsPhasePower χ e := ComplexStrictLanglandsQuotient.isPhasePower es
  have hψ : IsPhasePower ψ d := ComplexStrictLanglandsQuotient.isPhasePower ds
  have hle := prefix_le_of_boundaries (ordered_exponents hes hE) (ordered_exponents hds hD)
    htot' ?_
  · intro l
    by_cases hl : l ≤ n
    · rw [sum_take_exponent, sum_take_exponent]
      exact hle l hl
    · simpa [List.take_of_length_le, hds, hes, (le_of_not_ge hl)] using htot.le
  · intro a ha han hdrop
    have hn : n = a + ((n - (a + 1)) + 1) := by omega
    generalize hk : n - (a + 1) = k at hn
    subst hn
    have he (l : ℕ) (hl : l < a + k) : (e (l + 1)).re ≤ (e l).re :=
      ordered_exponents hes hE _ _ (by omega) (by omega)
    have hd (l : ℕ) (hl : l < a + k) : (d (l + 1)).re ≤ (d l).re :=
      ordered_exponents hds hD _ _ (by omega) (by omega)
    have hgap (l : ℕ) (hl : l + 1 = a) : (e (l + 1)).re < (e l).re := by
      have hla : a - 1 = l := by omega
      rw [hl, ← hla]
      exact hdrop
    obtain ⟨x, hx, hx0⟩ := exists_blockTerm_ne_zero (a := a) (k := k) (u := z) hχ he hz.1 hz1
    let x' : KF (a + (k + 1)) es := ⟨x, hx⟩
    obtain ⟨w, hw⟩ := hq.1 (p x')
    exact prefix_le_of_tailPower_le (a := a) (k := k) htot'
      (tailPower_le_of_coeff_eq (a := a) (k := k) complexBlockChartIntegrable
        complexBlockParabolicIntegration hχ hψ he hd hgap u.2.1 hx.1 v.2.1 w.val.2.1 hx0
        (fun g => (hTransfer w x' hw g).symm))

end Langlands.Archimedean.ComplexDominance
