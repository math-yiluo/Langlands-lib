import Langlands.Shimura.Unitary.HarrisBallDualLeviWeight
import Langlands.GroupScheme.MatrixRepresentationDenseCompact
import Langlands.Group.StarPolarRealization

/-! # The regular Hilbert-space action of the dual ball Levi -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open Matrix Langlands.Representation.GLHighestWeight
open scoped NNReal

variable {r : ℕ} (e : Fin r → ℕ) (s k : ℤ)

local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "dim" => hwDim (fun _ : Unit => e)
local notation "N" => Matrix (Fin dim) (Fin dim) ℂ
local notation "E" => EuclideanSpace ℂ (Fin dim)
local notation "ρ" => ballLeviDualHighestWeightMatrix e s k
local notation "op" => Matrix.toEuclideanCLM (n := Fin dim) (𝕜 := ℂ)

private theorem continuous_dual_matrix : Continuous (ρ) := by
  have hd : Continuous (Matrix.GeneralLinearGroup.det : Mˣ → ℂˣ) := by
    apply Units.continuous_iff.mpr
    refine ⟨Units.continuous_val.matrix_det, ?_⟩
    have h := (Units.continuous_val.comp continuous_inv :
      Continuous (fun g : Mˣ => (g⁻¹ : Mˣ).val)).matrix_det
    exact h.congr fun g => congrArg Units.val (map_inv Matrix.GeneralLinearGroup.det g)
  have hval : Continuous (fun p : Mˣ × ℂˣ => ((ρ) p).val) := by
    have h₁ := Units.continuous_val.comp ((continuous_zpow k).comp continuous_snd :
      Continuous (fun p : Mˣ × ℂˣ => (p.2 ^ k : ℂˣ)))
    have h₂ := Units.continuous_val.comp ((continuous_zpow s).comp (hd.comp continuous_fst) :
      Continuous (fun p : Mˣ × ℂˣ => (Matrix.GeneralLinearGroup.det p.1 ^ s : ℂˣ)))
    have h₃ := ((continuous_hwEval_single e).comp
      (Units.continuous_val.comp (continuous_inv.comp continuous_fst) :
        Continuous (fun p : Mˣ × ℂˣ => (p.1⁻¹ : Mˣ).val))).matrix_transpose
    exact ((h₁.mul h₂).smul h₃).congr fun p => (ballLeviDualHighestWeightMatrix_val e s k p.1 p.2).symm
  refine Units.continuous_iff.mpr ⟨hval, (hval.comp continuous_inv).congr (fun p => ?_)⟩
  change ((ρ) p⁻¹).val = (((ρ) p)⁻¹).val
  rw [map_inv]

private def conjugatedMatrix (Q : Nˣ) (b : N) : N := Q.val * b * (Q⁻¹ : Nˣ).val

private theorem exists_unitary_ballLeviDualHighestWeightMatrix :
    ∃ Q : Nˣ, ∀ g : Mˣ, g.val ∈ Matrix.unitaryGroup (Fin r) ℂ →
      conjugatedMatrix e Q (((ρ) (g, 1)).val) ∈ Matrix.unitaryGroup (Fin dim) ℂ := by
  let η : Matrix.unitaryGroup (Fin r) ℂ →* Nˣ :=
    (ρ).comp ((MonoidHom.inl Mˣ ℂˣ).comp Unitary.toUnits)
  have hι : Continuous (Unitary.toUnits : Matrix.unitaryGroup (Fin r) ℂ → Mˣ) := by
    rw [Units.continuous_iff]
    exact ⟨continuous_subtype_val, (continuous_star.comp continuous_subtype_val).congr fun _ => rfl⟩
  have hη : Continuous η := (continuous_dual_matrix e s k).comp (hι.prodMk continuous_const)
  let : CompactSpace (Matrix.unitaryGroup (Fin r) ℂ) :=
    isCompact_iff_compactSpace.mp Langlands.Group.StarPolarCyclic.isCompact_unitaryGroup
  obtain ⟨H, hpos, hH⟩ := Langlands.Group.DenseCompactForm.exists_posDef_invariant η.range
    (isCompact_range hη)
  obtain ⟨B, hB⟩ := Langlands.Group.StarPolarCyclic.exists_eq_star_mul_self_of_posDef hpos
  have hBU : IsUnit B := isUnit_of_mul_isUnit_right (hB ▸ H.isUnit)
  let Q := hBU.unit
  have hQ : H.val = star Q.val * Q.val := hB.trans (by rw [hBU.unit_spec])
  refine ⟨Q, fun g hg => ?_⟩
  let b := (ρ) (g, 1)
  have hb : b ∈ η.range := ⟨⟨g.val, hg⟩, congrArg (fun u : Mˣ => (ρ) (u, 1)) (Units.ext rfl)⟩
  have h := congrArg Units.val (hH b hb)
  change star b.val * H.val * b.val = H.val at h
  rw [hQ] at h
  let u := Q * b * Q⁻¹
  change u.val ∈ unitary N
  apply u.isUnit.mem_unitary_iff_star_mul_self.mpr
  change star (Q.val * b.val * (Q⁻¹ : Nˣ).val) * (Q.val * b.val * (Q⁻¹ : Nˣ).val) = 1
  rw [star_mul, star_mul]
  calc
    _ = star (Q⁻¹ : Nˣ).val * (star b.val * (star Q.val * Q.val) * b.val) * (Q⁻¹ : Nˣ).val := by
      noncomm_ring
    _ = star (Q⁻¹ : Nˣ).val * (star Q.val * Q.val) * (Q⁻¹ : Nˣ).val := by rw [h]
    _ = star (Q.val * (Q⁻¹ : Nˣ).val) * (Q.val * (Q⁻¹ : Nˣ).val) := by
      rw [star_mul]
      noncomm_ring
    _ = 1 := by rw [Units.mul_inv, star_one, one_mul]

/-- A basis change making the positive compact block act by unitary matrices. -/
def ballLeviDualUnitaryBasis : Nˣ :=
  (exists_unitary_ballLeviDualHighestWeightMatrix e s k).choose

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- Interpret a matrix in Euclidean space after a specified change of basis. -/
def ballLeviDualOperator (Q : Nˣ) : N →L[ℂ] (E →L[ℂ] E) :=
  ((op).toAlgEquiv.toLinearMap.comp ((LinearMap.mulRight ℂ (Q⁻¹ : Nˣ).val).comp
    (LinearMap.mulLeft ℂ Q.val))).toContinuousLinearMap

/-- The operator of a matrix is its conjugate by the basis change in Euclidean coordinates. -/
theorem ballLeviDualOperator_apply (Q : Nˣ) (a : N) :
    ballLeviDualOperator e Q a = (op) (Q.val * a * (Q⁻¹ : Nˣ).val) :=
  rfl

private theorem ballLeviDualOperator_one (Q : Nˣ) : ballLeviDualOperator e Q 1 = 1 := by
  rw [ballLeviDualOperator_apply, mul_one, Units.mul_inv, map_one]

private theorem ballLeviDualOperator_mul (Q : Nˣ) (a b : N) :
    ballLeviDualOperator e Q (a * b) = ballLeviDualOperator e Q a * ballLeviDualOperator e Q b := by
  change (op) (Q.val * (a * b) * (Q⁻¹ : Nˣ).val) =
    (op) (Q.val * a * (Q⁻¹ : Nˣ).val) * (op) (Q.val * b * (Q⁻¹ : Nˣ).val)
  rw [← map_mul]
  congr 1
  calc
    _ = Q.val * a * ((Q⁻¹ : Nˣ).val * Q.val) * b * (Q⁻¹ : Nˣ).val := by
      rw [Units.inv_mul, mul_one, mul_assoc Q.val a b]
    _ = _ := by noncomm_ring

private abbrev dualLeviEvaluation (a : A) : N :=
  (ballLeviDualHighestWeightPolynomials e s k).map (MvPolynomial.eval (ballLeviEntries a))

private theorem dualLeviEvaluation_block (g : Mˣ) (z : ℂˣ) :
    dualLeviEvaluation e s k (ballLevi (g : M) (z : ℂ)) = ((ρ) (g, z)).val :=
  eval_ballLeviDualHighestWeightPolynomials e s k g z

private theorem continuousOn_leviEntries : ContinuousOn (ballLeviEntries (r := r)) (ballComplexLeviSet r) := by
  have hi : ContinuousOn (Inv.inv : A → A) (ballComplexLeviSet r) := by
    intro a ha
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det a).mp ha.1).ne_zero
  apply continuousOn_pi.mpr
  intro i
  cases i with
  | inl i =>
    exact ((continuous_apply i.2).comp (continuous_apply i.1)).continuousOn
  | inr i =>
    exact ((continuous_apply i.2).comp (continuous_apply i.1)).comp_continuousOn hi

private theorem continuousOn_dualLeviEvaluation :
    ContinuousOn (dualLeviEvaluation e s k) (ballComplexLeviSet r) := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  exact (MvPolynomial.continuous_eval (ballLeviDualHighestWeightPolynomials e s k i j)).comp_continuousOn
    continuousOn_leviEntries

private theorem isometry_dual_unitary_block (g : Mˣ) (z : ℂˣ)
    (hg : g.val ∈ Matrix.unitaryGroup (Fin r) ℂ) (hz : star (z : ℂ) * (z : ℂ) = 1)
    (v : E) :
    ‖ballLeviDualOperator e (ballLeviDualUnitaryBasis e s k) (((ρ) (g, z)).val) v‖ = ‖v‖ := by
  let Q := ballLeviDualUnitaryBasis e s k
  have hQ := (exists_unitary_ballLeviDualHighestWeightMatrix e s k).choose_spec g hg
  have hu : (op) (conjugatedMatrix e Q (((ρ) (g, 1)).val)) ∈ unitary (E →L[ℂ] E) :=
    Unitary.map_mem (op) (show _ ∈ unitary N from hQ)
  have h := ContinuousLinearMap.norm_map_of_mem_unitary hu v
  have hz' : ‖(z : ℂ)‖ = 1 := by
    have hsq : Complex.normSq (z : ℂ) = 1 := Complex.ofReal_injective
      (by rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def, hz, Complex.ofReal_one])
    rw [Complex.normSq_eq_norm_sq] at hsq
    nlinarith [norm_nonneg (z : ℂ)]
  have hpow : ‖(z ^ k : ℂˣ).val‖ = 1 := by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, hz', _root_.one_zpow]
  have hscalar : ((ρ) (g, z)).val = (z ^ k : ℂˣ).val • ((ρ) (g, 1)).val := by
    rw [ballLeviDualHighestWeightMatrix_val, ballLeviDualHighestWeightMatrix_val, _root_.one_zpow,
      Units.val_one, one_mul, smul_smul]
  rw [hscalar, map_smul, _root_.smul_apply, norm_smul, hpow, one_mul]
  exact h

/-- The regular dual highest-weight action on the Euclidean model, with the compact stabilizer
acting by isometries. -/
def ballLeviDualAction : BallLeviAction r E where
  toFun a := ballLeviDualOperator e (ballLeviDualUnitaryBasis e s k) (dualLeviEvaluation e s k a)
  map_one := by
    have h := dualLeviEvaluation_block e s k (1 : Mˣ) (1 : ℂˣ)
    rw [Units.val_one, Units.val_one, ballLevi_one, ← Prod.one_eq_mk, map_one, Units.val_one] at h
    rw [h, ballLeviDualOperator_one]
  map_mul {a b} ha hb := by
    obtain ⟨g, z, rfl⟩ := exists_ballLevi_of_mem_complexLeviSet ha
    obtain ⟨g', z', rfl⟩ := exists_ballLevi_of_mem_complexLeviSet hb
    rw [ballLevi_mul, ← Units.val_mul, ← Units.val_mul, dualLeviEvaluation_block,
      dualLeviEvaluation_block, dualLeviEvaluation_block]
    change ballLeviDualOperator e _ (((ρ) ((g, z) * (g', z'))).val) = _
    rw [map_mul, Units.val_mul, ballLeviDualOperator_mul]
  norm_map {a} ha v := by
    obtain ⟨g, z, rfl⟩ := exists_ballLevi_of_mem_complexLeviSet (ballStabilizerSet_subset_complexLeviSet ha)
    obtain ⟨hg, hz⟩ := (ballLevi_mem_stabilizerSet_iff g.val z.val).mp ha
    rw [dualLeviEvaluation_block]
    exact isometry_dual_unitary_block e s k g z (show g.val ∈ unitary M from
      g.isUnit.mem_unitary_iff_star_mul_self.mpr hg) hz v
  continuousOn := (ballLeviDualOperator e (ballLeviDualUnitaryBasis e s k)).continuous.comp_continuousOn
    (continuousOn_dualLeviEvaluation e s k)

/-- On block-diagonal units, the action is the dual matrix model with the chosen basis change. -/
theorem ballLeviDualAction_apply_block (g : Mˣ) (z : ℂˣ) :
    (ballLeviDualAction e s k).toFun (ballLevi (g : M) (z : ℂ)) =
      ballLeviDualOperator e (ballLeviDualUnitaryBasis e s k) (((ρ) (g, z)).val) :=
  congrArg (ballLeviDualOperator e (ballLeviDualUnitaryBasis e s k)) (dualLeviEvaluation_block e s k g z)

/-- The Euclidean action is a finite sum of fixed operators times polynomial evaluations. -/
theorem isRegular_ballLeviDualAction : (ballLeviDualAction e s k).IsRegular := by
  let t := (Fintype.equivFin (Fin dim × Fin dim)).symm
  let p := ballLeviDualHighestWeightPolynomials e s k
  let J := ballLeviDualOperator e (ballLeviDualUnitaryBasis e s k)
  refine ⟨_, fun l => p (t l).1 (t l).2, fun l => J (Matrix.single (t l).1 (t l).2 1), ?_⟩
  intro a _
  let m := dualLeviEvaluation e s k a
  change J m = ∑ l, m (t l).1 (t l).2 • J (Matrix.single (t l).1 (t l).2 1)
  have hs (i j : Fin dim) : Matrix.single i j (m i j) = m i j • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  calc
    J m = J (∑ i, ∑ j, Matrix.single i j (m i j)) := congrArg J (Matrix.matrix_eq_sum_single m)
    _ = ∑ i, ∑ j, m i j • J (Matrix.single i j 1) := by simp only [map_sum, hs, map_smul]
    _ = ∑ ij : Fin dim × Fin dim, m ij.1 ij.2 • J (Matrix.single ij.1 ij.2 1) := by
      rw [Fintype.sum_prod_type]
    _ = _ := (t.sum_comp _).symm

/-- The section weight of the regular dual Levi action when the scalar exponent gives the
uniform density bound. -/
def ballLeviDualSectionWeight (hsk : (r : ℤ) + 1 ≤ k - s) : BallSectionWeight r E :=
  let h := exists_ballLeviDualHighestWeight_bound e s k hsk
    (ballLeviDualOperator e (ballLeviDualUnitaryBasis e s k))
  (ballLeviDualAction e s k).sectionWeight h.choose h.choose_spec

/-- The section weight evaluates the action on the reflection trivialization. -/
theorem ballLeviDualSectionWeight_apply (hsk : (r : ℤ) + 1 ≤ k - s) (z : Fin r → ℂ) :
    (ballLeviDualSectionWeight e s k hsk).toFun z = (ballLeviDualAction e s k).toFun (ballLeviTrivialization z) :=
  rfl

end Langlands.Shimura
