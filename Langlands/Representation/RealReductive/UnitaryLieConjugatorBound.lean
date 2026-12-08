import Langlands.Representation.RealReductive.UnitaryRegularOrbital
import Langlands.Representation.RealReductive.UnitaryTorusMass

/-!
# A quantitative bound on unitary Lie-algebra conjugators

On separated angle sets, Lagrange spectral projections bound the entries
of a conjugator by powers of the reciprocal of the minimum eigenvalue gap.
-/

open Function Langlands.Shimura Matrix Set Topology
open scoped BigOperators Classical Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

open private spectralDenominator from
  Langlands.Shimura.PEL.HarrisShelstadRegularCompactness
open private norm_spectralProjection_conj_apply from
  Langlands.Representation.RealReductive.UnitaryRegularOrbital

private theorem linfty_opNorm_le_of_entry_norm_le {m n : Type*} [Fintype m] [Fintype n]
    (Y : Matrix m n ℂ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i j, ‖Y i j‖ ≤ B) :
    ‖Y‖ ≤ Fintype.card n * B := by
  let C : ℝ := Fintype.card n * B
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) hB
  have hsup : (Finset.univ.sup fun i : m => ∑ j : n, ‖Y i j‖₊) ≤ C.toNNReal := by
    refine Finset.sup_le fun i _ => ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal C hC, NNReal.coe_sum]
    exact (Finset.sum_le_sum fun j _ => h i j).trans_eq (by simp [C, nsmul_eq_mul])
  simpa only [linfty_opNorm_def, Real.coe_toNNReal C hC] using NNReal.coe_mono hsup

private theorem norm_entry_le_linfty_opNorm {m n : Type*} [Fintype m] [Fintype n]
    (Y : Matrix m n ℂ) (i : m) (j : n) : ‖Y i j‖ ≤ ‖Y‖ := by
  rw [linfty_opNorm_def]
  exact NNReal.coe_mono
    ((Finset.single_le_sum (f := fun l => ‖Y i l‖₊) (fun _ _ => bot_le) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun k : m => ∑ l : n, ‖Y k l‖₊) (Finset.mem_univ i)))

private theorem norm_spectralProjection_le_of_gap {n : ℕ} (d : Fin n → ℂ) (k : Fin n)
    (Y : Matrix (Fin n) (Fin n) ℂ) {δ R S : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hR : 0 ≤ R) (hY : ‖Y‖ ≤ S) (hd : ∀ j, ‖d j‖ ≤ R)
    (hgap : ∀ j, j ≠ k → δ ≤ ‖d k - d j‖) :
    ‖Langlands.RealReductive.diagonalSpectralProjection d k Y‖ ≤ ((1 + R + S) / δ) ^ n := by
  let t := Finset.univ.erase k
  have hS : 0 ≤ S := (norm_nonneg _).trans hY
  have hC : 1 ≤ (1 + R + S) / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hden : δ ^ t.card ≤ ‖spectralDenominator d k‖ := by
    unfold spectralDenominator
    rw [norm_prod, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hδ.le) fun j hj => hgap j (Finset.mem_erase.mp hj).1
  have hnum : ‖indexProduct Y t d‖ ≤ (1 + R + S) ^ t.card := by
    refine (norm_indexProduct_le Y t d).trans ?_
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => by linarith [hd j]
  have hcard : t.card ≤ n := by simpa only [Fintype.card_fin] using t.card_le_univ
  change ‖(spectralDenominator d k)⁻¹ • indexProduct Y t d‖ ≤ _
  calc
    _ ≤ (δ ^ t.card)⁻¹ * (1 + R + S) ^ t.card := by
      refine (norm_smul_le _ _).trans ?_
      rw [norm_inv]
      exact mul_le_mul (inv_anti₀ (pow_pos hδ _) hden) hnum (norm_nonneg _) (by positivity)
    _ = ((1 + R + S) / δ) ^ t.card := by rw [div_pow, div_eq_mul_inv, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ hC hcard

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n

/-- Every pair of angles within a factor has gap at least `δ`. -/
def HasUnitaryLieAngleSeparation (δ : ℝ) (θ : Angles) : Prop :=
  ∀ i (k l : Fin n), k ≠ l → δ ≤ |θ (i, k) - θ (i, l)|

/-- Conjugate the imaginary diagonal by a fixed unitary group element. -/
def unitaryLieAngleConjugation (g : G) : Angles →L[ℝ] A :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => unitaryMatrices ι n p g⁻¹ * torusAngleMap ι n θ * unitaryMatrices ι n p g
      map_add' := fun θ ψ => by rw [map_add, mul_add, add_mul]
      map_smul' := fun r θ => by simp }

theorem continuous_unitaryLieAngleConjugation :
    Continuous (unitaryLieAngleConjugation (ι := ι) (n := n) (p := p)) := by
  apply continuous_clm_apply.mpr
  intro θ
  exact ((isClosedEmbedding_unitaryMatrices.continuous.comp continuous_inv).mul
    continuous_const).mul isClosedEmbedding_unitaryMatrices.continuous

/-- Bounds on the angles and their conjugate, with a positive lower bound
on the gaps, give an explicit polynomial bound on the matrix of the
conjugator. -/
theorem norm_unitaryMatrices_le_of_lieAngleConjugation (g : G) (θ : Angles)
    {δ R S : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hsep : HasUnitaryLieAngleSeparation δ θ) (hθ : ‖θ‖ ≤ R)
    (hY : ‖unitaryLieAngleConjugation g θ‖ ≤ S) :
    ‖unitaryMatrices ι n p g‖ ≤ (max 1 (n : ℝ)) * ((1 + R + S) / δ) ^ n := by
  let Y := unitaryLieAngleConjugation g θ
  let B := ((1 + R + S) / δ) ^ n
  have hR : 0 ≤ R := (norm_nonneg _).trans hθ
  have hS : 0 ≤ S := (norm_nonneg _).trans hY
  have hB : 1 ≤ B := one_le_pow₀ ((le_div_iff₀ hδ).mpr (by linarith))
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  refine (linfty_opNorm_le_of_entry_norm_le _ (zero_le_one.trans hB) ?_).trans ?_
  · intro k l
    let d (j : Fin n) : ℂ := (θ (i, j) : ℂ) * Complex.I
    have hd (j : Fin n) : ‖d j‖ ≤ R := by
      simpa only [d, norm_mul, Complex.norm_I, mul_one, Complex.norm_real] using
        (norm_le_pi_norm θ (i, j)).trans hθ
    have hgap (j j' : Fin n) (h : j ≠ j') : δ ≤ ‖d j - d j'‖ := by
      rw [show d j - d j' = ((θ (i, j) - θ (i, j') : ℝ) : ℂ) * Complex.I by
        simp only [d, Complex.ofReal_sub, sub_mul]]
      simpa only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        using hsep i j j' h
    have hinj : Injective d := by
      intro j j' hj
      by_contra h
      have hh := hgap j j' h
      rw [hj, sub_self, norm_zero] at hh
      exact hδ.not_ge hh
    have hYi : ‖Y i‖ ≤ S := (norm_le_pi_norm Y i).trans hY
    have hP := norm_spectralProjection_le_of_gap d k (Y i) hδ hδ₁ hR hYi hd
      (fun j hj => hgap k j hj.symm)
    have he := (norm_entry_le_linfty_opNorm
      (Langlands.RealReductive.diagonalSpectralProjection d k (Y i)) l l).trans hP
    change ‖Langlands.RealReductive.diagonalSpectralProjection d k
      (unitaryMatrices ι n p g⁻¹ i * diagonal d * unitaryMatrices ι n p g i) l l‖ ≤ B at he
    rw [norm_spectralProjection_conj_apply g i d hinj] at he
    by_cases h : ‖unitaryMatrices ι n p g i k l‖ ≤ 1
    · exact h.trans hB
    · exact (le_self_pow₀ (le_of_not_ge h) (by decide : (2 : ℕ) ≠ 0)).trans he
  · simpa only [Fintype.card_fin] using
      mul_le_mul_of_nonneg_right (le_max_right 1 (n : ℝ)) (zero_le_one.trans hB)

end

end Langlands.RealReductive
