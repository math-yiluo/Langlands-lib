import Langlands.Global.AdelicFunctoriality.Norm
import Langlands.Global.Factors.HeckeEulerProduct
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! # Convergence of special unitary volume factors -/

noncomputable section

open NumberField
open scoped BigOperators NNReal NumberField

set_option autoImplicit false

namespace Langlands.Global

/-- The normalized special unitary point-count expression with residue size `q`
and with sign `1` in the split case and `-1` in the nonsplit case. -/
def specialUnitaryEulerVolume (n q : ℕ) (sign : ℝ) : ℝ≥0 :=
  ∏ j ∈ Finset.Icc 2 n, Real.toNNReal (1 - sign ^ j * (q : ℝ) ^ (-(j : ℝ)))

variable {F : Type*} [Field F] [NumberField F]

private theorem hasProd_pos_specialUnitaryEulerVolume_term (S : Set (FinitePlace F))
    (sign : FinitePlace F → ℝ) (hsign : ∀ v, |sign v| ≤ 1) {j : ℕ} (hj : 2 ≤ j) :
    ∃ L : ℝ≥0, 0 < L ∧ HasProd (fun v : S =>
      Real.toNNReal (1 - sign v ^ j * (Ideal.absNorm v.val.asIdeal : ℝ) ^ (-(j : ℝ)))) L := by
  have hj' : (1 : ℝ) < j := by exact_mod_cast (show 1 < j by omega)
  let r (v : S) := (Ideal.absNorm v.val.asIdeal : ℝ) ^ (-(j : ℝ))
  let d (v : S) := -(sign v ^ j * r v)
  have hr (v : S) : 0 ≤ r v := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hnorm (v : S) : ‖d v‖ ≤ r v := by
    change ‖-(sign v ^ j * r v)‖ ≤ r v
    rw [norm_neg, norm_mul, norm_pow, Real.norm_of_nonneg (hr v), Real.norm_eq_abs]
    exact mul_le_of_le_one_left (hr v) (pow_le_one₀ (abs_nonneg _) (hsign v))
  have hpos (v : S) : 0 < 1 + d v := by
    have hq : (1 : ℝ) < (Ideal.absNorm v.val.asIdeal : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val
    have hlt : ‖d v‖ < 1 :=
      (hnorm v).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith))
    rw [Real.norm_eq_abs] at hlt
    linarith [(abs_lt.mp hlt).1]
  have hd : Summable d :=
    ((HeckeEulerProduct.summable_absNorm_rpow (K := F) hj').subtype S).of_norm_bounded hnorm
  have hlog := Real.summable_log_one_add_of_summable hd
  have hprod := Real.hasProd_of_hasSum_log hpos hlog.hasSum
  let L : ℝ≥0 := ⟨Real.exp (∑' v : S, Real.log (1 + d v)), (Real.exp_pos _).le⟩
  refine ⟨L, Real.exp_pos _, ?_⟩
  change HasProd (fun v : S => Real.toNNReal (1 + d v)) L
  apply NNReal.tendsto_coe.mp
  have hcoe (v : S) : (Real.toNNReal (1 + d v) : ℝ) = 1 + d v :=
    Real.coe_toNNReal _ (hpos v).le
  have hL : (L : ℝ) = Real.exp (∑' v : S, Real.log (1 + d v)) := rfl
  simpa only [HasProd, Function.comp_def, NNReal.coe_prod, hcoe, hL] using hprod

/-- Over any set of finite places, the product of the special unitary volume
factors converges to a positive value. -/
theorem hasProd_pos_specialUnitaryEulerVolume (S : Set (FinitePlace F))
    (n : ℕ) (sign : FinitePlace F → ℝ) (hsign : ∀ v, |sign v| ≤ 1) :
    ∃ L : ℝ≥0, 0 < L ∧ HasProd (fun v : S =>
      specialUnitaryEulerVolume n (Ideal.absNorm v.val.asIdeal) (sign v)) L := by
  let term (j : ℕ) (v : S) :=
    Real.toNNReal (1 - sign v ^ j * (Ideal.absNorm v.val.asIdeal : ℝ) ^ (-(j : ℝ)))
  let L (j : ℕ) := ∏' v, term j v
  have hterm (j : ℕ) (hj : j ∈ Finset.Icc 2 n) : 0 < L j ∧ HasProd (term j) (L j) := by
    obtain ⟨value, hpos, hprod⟩ :=
      hasProd_pos_specialUnitaryEulerVolume_term S sign hsign (Finset.mem_Icc.mp hj).1
    have heq : L j = value := hprod.tprod_eq
    rw [heq]
    exact ⟨hpos, hprod⟩
  exact ⟨_, Finset.prod_pos fun i hi => (hterm i hi).1,
    hasProd_prod fun i hi => (hterm i hi).2⟩

open IsDedekindDomain AdelicFunctoriality

/-- The product still converges positively when the factors are grouped by
the finite places of a base field. -/
theorem hasProd_pos_specialUnitaryEulerVolume_above
    {E : Type*} [Field E] [NumberField E] [Algebra F E]
    (S : Set (FinitePlace F)) (n : ℕ) (sign : FinitePlace E → ℝ) (hsign : ∀ w, |sign w| ≤ 1) :
    ∃ L : ℝ≥0, 0 < L ∧ HasProd (fun v : S => ∏ w : FinitePlacesAbove E v.val,
      specialUnitaryEulerVolume n (Ideal.absNorm w.val.asIdeal) (sign w)) L := by
  let U : Set (FinitePlace E) := {w | w.under (𝓞 F) ∈ S}
  let e : (Σ v : S, FinitePlacesAbove E v.val) ≃ U := {
    toFun := fun x => ⟨x.2.val, by
      change x.2.val.under (𝓞 F) ∈ S
      rw [finitePlacesAbove_under x.1.val x.2]
      exact x.1.property⟩
    invFun := fun w => ⟨⟨w.val.under (𝓞 F), w.property⟩, ⟨w.val, ⟨rfl⟩⟩⟩
    left_inv := by
      rintro ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
      have h : w.under (𝓞 F) = v :=
        finitePlacesAbove_under v (⟨w, hw⟩ : FinitePlacesAbove E v)
      subst v
      rfl
    right_inv := fun _ => rfl }
  obtain ⟨L, hpos, hprod⟩ := hasProd_pos_specialUnitaryEulerVolume U n sign hsign
  refine ⟨L, hpos, (e.hasProd_iff.mpr hprod).sigma fun v => ?_⟩
  exact hasProd_fintype _

end Langlands.Global
