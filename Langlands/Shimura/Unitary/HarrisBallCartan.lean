import Langlands.Shimura.Unitary.ComplexMatrixInvolution
import Langlands.Shimura.Unitary.HarrisBallRadialMeasure
import Langlands.Shimura.Unitary.HarrisRankOneGeneration
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! The split one-parameter subgroup and compact orbits on the Harris ball. -/

noncomputable section

open Matrix NormedSpace Set
open scoped Matrix.Norms.Operator

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000

namespace Langlands.Shimura

open Langlands.Algebra.RankOneMatrix (splitElement weight wittBasis wittConjugation)
open Langlands.LinearLieGroup (isExpLieAlgebra_of_isClosed)
open ComplexMatrix (signatureAdjoint_entry)

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "m" => (r + 1)
local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "A" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "G" => HarrisUnitaryGroup (r + 2) I d
local notation "K" => harrisUnitaryCompact (r + 2) I d
local notation "B" => HarrisNegativeBall (r + 1)

private abbrev witt (r : ℕ) := wittConjugation (harrisWitt_indices_ne r)

private theorem witt_diagonal (v : Fin (r + 2) → ℂ) :
    witt r (diagonal v) =
      diagonal (fun i => if i = a ∨ i = b then (v a + v b) / 2 else v i) +
        (Matrix.single a b ((v a - v b) / 2) + Matrix.single b a ((v a - v b) / 2)) := by
  have hab := harrisWitt_indices_ne r
  ext i j
  simp only [witt, wittConjugation, AlgEquiv.trans_apply, Matrix.toLinAlgEquiv'_symm,
    LinearMap.toMatrixAlgEquiv'_apply, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, Matrix.toLinAlgEquiv'_apply,
    Matrix.add_apply, diagonal_apply, Matrix.single_apply]
  rw [show diagonal v *ᵥ (wittBasis hab).symm (Pi.single j 1) = _ from
    funext (Matrix.mulVec_diagonal v ((wittBasis hab).symm (Pi.single j 1)))]
  change wittBasis hab (fun k => v k * (wittBasis hab).symm (Pi.single j 1) k) i = _
  by_cases hia : i = a
  · subst i
    by_cases hja : j = a
    · subst j
      simp [wittBasis, hab, hab.symm, div_eq_mul_inv]
      ring
    by_cases hjb : j = b
    · subst j
      simp [wittBasis, hab, hab.symm, div_eq_mul_inv]
      ring
    simp [wittBasis, hab.symm, Ne.symm hja, Ne.symm hjb]
  by_cases hib : i = b
  · subst i
    by_cases hja : j = a
    · subst j
      simp [wittBasis, hab, hab.symm, div_eq_mul_inv]
      ring
    by_cases hjb : j = b
    · subst j
      simp [wittBasis, hab, hab.symm, div_eq_mul_inv]
      ring
    simp [wittBasis, hab, hab.symm, Ne.symm hja, Ne.symm hjb]
  by_cases hij : i = j
  · subst j
    simp [wittBasis, hia, hib, Ne.symm hia, Ne.symm hib]
  · simp [wittBasis, hia, hib, hij, Ne.symm hia, Ne.symm hib]

variable (r) in
private def splitMatrix : A := Matrix.single a b 1 + Matrix.single b a 1

private theorem witt_splitElement :
    witt r (splitElement a b) = splitMatrix r := by
  have hab := harrisWitt_indices_ne r
  rw [splitElement, witt_diagonal]
  have hz : (fun i : Fin (r + 2) =>
      if i = a ∨ i = b then ((weight a b a : ℂ) + (weight a b b : ℂ)) / 2
      else (weight a b i : ℂ)) = 0 := by
    funext i
    by_cases hi : i = a ∨ i = b
    · simp [hi, hab]
    · simp [weight, not_or.mp hi]
  rw [hz]
  simp [splitMatrix, hab]

private theorem signatureAdjoint_splitMatrix :
    signatureAdjoint (r + 2) m (splitMatrix r) = -splitMatrix r := by
  have hab := harrisWitt_indices_ne r
  ext i j
  rw [signatureAdjoint_entry]
  by_cases hia : i = a
  · subst i
    by_cases hjb : j = b
    · subst j
      simp [splitMatrix, hab, hab.symm]
    · simp [splitMatrix, Ne.symm hjb, hab.symm]
  by_cases hib : i = b
  · subst i
    by_cases hja : j = a
    · subst j
      simp [splitMatrix, hab, hab.symm]
    · simp [splitMatrix, Ne.symm hja, hab]
  · simp [splitMatrix, Ne.symm hia, Ne.symm hib]

/-- The tangent of the split subgroup in the actual unitary exponential model. -/
def harrisBallSplitGenerator (I : Type) [Fintype I] [DecidableEq I] (d : I) (r : ℕ) :
    HarrisUnitaryLieModel (r + 2) I d := by
  let X : I → Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ := Pi.single d (splitMatrix r)
  have hX : harrisArchimedeanInvolution (r + 2) I d X = -X := by
    funext i
    change signatureAdjoint (r + 2) (if i = d then (r + 2) - 1 else r + 2) (X i) = -(X i)
    by_cases hi : i = d
    · subst i
      simpa [X] using (signatureAdjoint_splitMatrix (r := r))
    · simp [X, Pi.single_eq_of_ne hi]
  exact ⟨X, mem_harrisUnitaryLieModel_iff.mpr hX⟩

/-- In the complex Lie algebra, the split generator is diagonal in Witt coordinates. -/
theorem harrisBallSplitGenerator_eq_wittLie :
    (harrisBallSplitGenerator I d r : I → A) =
      (harrisWittLie d r (splitElement a b)).matrices := by
  rw [harrisWittLie_matrices]
  change Pi.single (M := fun _ : I => A) d (splitMatrix r) =
    Pi.single d (witt r (splitElement a b))
  rw [witt_splitElement]

/-- The one-parameter group of boosts in the first and last distinguished coordinates. -/
def harrisBallBoost (I : Type) [Fintype I] [DecidableEq I] (d : I) (r : ℕ) (t : ℝ) :
    HarrisUnitaryGroup (r + 2) I d :=
  harrisUnitaryExp (r + 2) I d (t • harrisBallSplitGenerator I d r)

@[simp] theorem harrisBallBoost_zero : harrisBallBoost I d r 0 = 1 := by
  rw [harrisBallBoost, zero_smul, harrisUnitaryExp_zero]

theorem harrisBallBoost_add (s t : ℝ) :
    harrisBallBoost I d r (s + t) = harrisBallBoost I d r s * harrisBallBoost I d r t :=
  (isExpLieAlgebra_of_isClosed _ (isClosed_harrisUnitaryGroup (r + 2) I d)).expG_add_smul _ s t

theorem continuous_harrisBallBoost : Continuous (harrisBallBoost I d r) :=
  (isExpLieAlgebra_of_isClosed _ (isClosed_harrisUnitaryGroup (r + 2) I d)).continuous_expG.comp
    (continuous_id.smul continuous_const)

/-- The distinguished matrix of the split subgroup in signature coordinates. -/
theorem harrisBallBoost_matrix_distinguished (t : ℝ) :
    harrisUnitaryMatrix (harrisBallBoost I d r t) d =
      diagonal (fun i => if i = a ∨ i = b then (Real.cosh t : ℂ) else 1) +
        (Matrix.single a b (Real.sinh t : ℂ) + Matrix.single b a (Real.sinh t : ℂ)) := by
  have hab := harrisWitt_indices_ne r
  let : CompleteSpace A := FiniteDimensional.complete ℂ A
  rw [harrisBallBoost, harrisUnitaryMatrix_exp]
  change exp (t • Pi.single (M := fun _ : I => A) d (splitMatrix r)) d = _
  refine (@Pi.coe_exp I (fun _ : I => A) _ _ _ (fun _ => FiniteDimensional.complete ℂ A)
    (t • Pi.single d (splitMatrix r)) d).trans ?_
  change exp (t • Pi.single (M := fun _ : I => A) d (splitMatrix r) d) = _
  have hsmul : witt r (t • splitElement a b) = t • witt r (splitElement a b) :=
    ((witt r).toLinearMap.restrictScalars ℝ).map_smul t (splitElement a b)
  rw [Pi.single_eq_same, ← witt_splitElement, ← hsmul]
  refine (NormedSpace.map_exp (witt r) (witt r).toLinearMap.continuous_of_finiteDimensional
    (t • splitElement a b)).symm.trans ?_
  rw [splitElement, ← diagonal_smul]
  refine (congrArg (witt r) (Matrix.exp_diagonal (t • fun i => (weight a b i : ℂ)))).trans ?_
  rw [witt_diagonal]
  have he (i : Fin (r + 2)) :
      exp ((t • (fun j => (weight a b j : ℂ))) i) =
        if i = a then (Real.exp t : ℂ) else if i = b then (Real.exp (-t) : ℂ) else 1 := by
    by_cases hia : i = a
    · subst i
      simp [Pi.smul_apply, Complex.real_smul, ← Complex.exp_eq_exp_ℂ]
    by_cases hib : i = b
    · subst i
      simp [hia, Pi.smul_apply, Complex.real_smul, ← Complex.exp_eq_exp_ℂ]
    · simp [hia, hib, weight, Pi.smul_apply]
  simp only [Pi.exp_def, Pi.smul_apply] at he ⊢
  simp_rw [he]
  have hc : ((Real.exp t : ℂ) + (Real.exp (-t) : ℂ)) / 2 = (Real.cosh t : ℂ) := by
    rw [Real.cosh_eq]
    push_cast
    rfl
  have hs : ((Real.exp t : ℂ) - (Real.exp (-t) : ℂ)) / 2 = (Real.sinh t : ℂ) := by
    rw [Real.sinh_eq]
    push_cast
    rfl
  simp only [ite_true, hab.symm, ite_false, hc, hs]
  congr 1
  congr 1
  funext i
  by_cases hi : i = a ∨ i = b
  · rw [ite_eq_left hi, ite_eq_left hi]
  · have ⟨hia, hib⟩ := not_or.mp hi
    simp [hia, hib]

/-- The boost sends the origin to the distinguished real radius of the ball. -/
theorem harrisBallBoost_smul_origin_val (t : ℝ) :
    (harrisBallBoost I d r t • harrisBallOrigin m).val = Pi.single 0 (Real.tanh t : ℂ) := by
  rw [harrisBall_smul_val, harrisBallBoost_matrix_distinguished]
  funext i
  change harrisBallCoordinates (_, (0 : Fin m → ℂ)) i = _
  rw [harrisBallCoordinates_zero_apply]
  have hab := harrisWitt_indices_ne r
  have hi : i.castSucc ≠ b := Fin.castSucc_ne_last i
  by_cases hia : i = 0
  · subst i
    simp [show (0 : Fin m).castSucc = a from rfl, hab, hab.symm, Complex.tanh_eq_sinh_div_cosh]
  · have hia' : i.castSucc ≠ a := fun h => hia (Fin.castSucc_injective _ h)
    simp [hi, Ne.symm hi, Ne.symm hia', hab, hab.symm, hia, Pi.single_eq_of_ne]

local notation "A₊" => Matrix (Fin m) (Fin m) ℂ
local notation "A₋" => Matrix (Fin 1) (Fin 1) ℂ
local notation "E" => EuclideanSpace ℂ (Fin m)
local notation "blockReindex" => Matrix.reindexAlgEquiv ℂ ℂ
  (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ Fin (r + 2))

private def blockExtension (U : A₊) (V : A₋) : A :=
  blockReindex (fromBlocks U 0 0 V)

private theorem blockExtension_mul (U U' : A₊) (V V' : A₋) :
    blockExtension U V * blockExtension U' V' = blockExtension (U * U') (V * V') := by
  simp [blockExtension, fromBlocks_multiply]

private theorem blockExtension_one : blockExtension (r := r) 1 1 = 1 := by
  rw [blockExtension, fromBlocks_one, map_one]

private theorem blockExtension_star (U : A₊) (V : A₋) :
    star (blockExtension U V) = blockExtension (star U) (star V) := by
  simp [blockExtension, star_eq_conjTranspose, fromBlocks_conjTranspose]

private theorem blockExtension_signature :
    signatureMatrix (r + 2) m = blockExtension 1 (-1) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i <;>
    refine Fin.lastCases ?_ (fun j' => ?_) j
  · simp [signatureMatrix, blockExtension]
  · simp [signatureMatrix, blockExtension, (Fin.castSucc_ne_last j').symm]
  · simp [signatureMatrix, blockExtension]
  · simp [signatureMatrix, blockExtension, Matrix.one_apply, diagonal_apply,
      Nat.le_of_lt_succ i'.isLt]

private theorem signatureAdjoint_blockExtension (U : A₊) :
    signatureAdjoint (r + 2) m (blockExtension U 1) = blockExtension (star U) 1 := by
  change signatureMatrix (r + 2) m * star (blockExtension U 1) *
    signatureMatrix (r + 2) m = _
  rw [blockExtension_signature, blockExtension_star, blockExtension_mul, blockExtension_mul]
  simp

private def positiveUnit (U : Matrix.unitaryGroup (Fin m) ℂ) : Aˣ where
  val := blockExtension (U : A₊) 1
  inv := blockExtension (star (U : A₊)) 1
  val_inv := by
    rw [blockExtension_mul, Matrix.mem_unitaryGroup_iff.mp U.property, one_mul, blockExtension_one]
  inv_val := by
    rw [blockExtension_mul, Matrix.mem_unitaryGroup_iff'.mp U.property, one_mul, blockExtension_one]

private def positiveCompact (U : Matrix.unitaryGroup (Fin m) ℂ) : G := by
  let u : (I → A)ˣ := MulEquiv.piUnits.symm fun i : I => if i = d then positiveUnit U else 1
  refine ⟨u, (harrisArchimedeanInvolution (r + 2) I d).mem_unitary_iff u |>.mpr ?_⟩
  funext i
  change (↑(if i = d then positiveUnit U else (1 : Aˣ)) : A) *
    signatureAdjoint (r + 2) (if i = d then (r + 2) - 1 else r + 2)
      (↑(if i = d then positiveUnit U else (1 : Aˣ)) : A) = 1
  by_cases hi : i = d
  · rw [ite_eq_left hi, ite_eq_left hi, Nat.succ_sub_one]
    change blockExtension (U : A₊) 1 * signatureAdjoint (r + 2) m (blockExtension (U : A₊) 1) = 1
    rw [signatureAdjoint_blockExtension, blockExtension_mul,
      Matrix.mem_unitaryGroup_iff.mp U.property, one_mul, blockExtension_one]
  · simp [hi]

omit [Fintype I] in
private theorem positiveCompact_matrix (U : Matrix.unitaryGroup (Fin m) ℂ) :
    harrisUnitaryMatrix (positiveCompact (d := d) U) d = blockExtension (U : A₊) 1 := by
  change (↑(if d = d then positiveUnit U else (1 : Aˣ)) : A) = _
  rw [ite_eq_left rfl]
  rfl

omit [Fintype I] in
private theorem positiveCompact_smul_val (U : Matrix.unitaryGroup (Fin m) ℂ) (z : B) :
    (positiveCompact (d := d) U • z).val = (U : A₊) *ᵥ z.val := by
  rw [harrisBall_smul_val, positiveCompact_matrix]
  funext i
  change (blockExtension (U : A₊) 1 *ᵥ Fin.snoc z.val 1) i.castSucc /
    (blockExtension (U : A₊) 1 *ᵥ Fin.snoc z.val 1) b = _
  have hl : (blockExtension (U : A₊) 1 *ᵥ Fin.snoc z.val 1) b = 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, blockExtension]
  rw [hl, div_one]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, blockExtension]

omit [Fintype I] in
private theorem positiveCompact_mem (U : Matrix.unitaryGroup (Fin m) ℂ) :
    positiveCompact (d := d) U ∈ K := by
  rw [harrisUnitaryCompact_eq_ballStabilizer, MulAction.mem_stabilizer_iff]
  apply Subtype.ext
  rw [positiveCompact_smul_val]
  exact Matrix.mulVec_zero _

private theorem exists_unitary_first_column (x : E) (hx : ‖x‖ = 1) :
    ∃ U : Matrix.unitaryGroup (Fin m) ℂ, (U : A₊) *ᵥ Pi.single 0 1 = x.ofLp := by
  let v : Fin m → E := fun _ => x
  let s : Set (Fin m) := {0}
  have hv : Orthonormal ℂ (s.domRestrict v) := by
    apply (orthonormal_iff_ite).2
    intro i j
    have hij : i = j := Subtype.ext
      ((Set.mem_singleton_iff.mp i.property).trans (Set.mem_singleton_iff.mp j.property).symm)
    rw [ite_eq_left hij]
    exact inner_self_eq_one_of_norm_eq_one hx
  obtain ⟨basis, hbasis⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    finrank_euclideanSpace
  let std := EuclideanSpace.basisFun (Fin m) ℂ
  let U : Matrix.unitaryGroup (Fin m) ℂ :=
    ⟨std.toBasis.toMatrix basis, std.toMatrix_orthonormalBasis_mem_unitary basis⟩
  refine ⟨U, ?_⟩
  funext i
  rw [mulVec_single_one, col_apply]
  change std.toBasis.toMatrix basis i 0 = _
  rw [Module.Basis.toMatrix_apply, hbasis 0 (Set.mem_singleton _)]
  rfl

/-- Every ball point lies in the compact orbit of the boost point at its split radius. -/
theorem exists_harrisCompact_smul_boost_origin (z : B) :
    ∃ k : K, (k : G) • (harrisBallBoost I d r (harrisBallRadius z) • harrisBallOrigin m) = z := by
  let w : E := WithLp.toLp 2 z.val
  have hnorm : ‖w‖ ^ 2 = harrisBallNormSq z.val := by
    simp [w, EuclideanSpace.norm_sq_eq, harrisBallNormSq, Complex.normSq_eq_norm_sq]
  by_cases hw : w = 0
  · have hz : z = harrisBallOrigin m := Subtype.ext (congrArg WithLp.ofLp hw)
    have hrad : harrisBallRadius (harrisBallOrigin m) = 0 := by
      simp [harrisBallRadius, harrisBallOrigin, harrisBallNormSq, Real.artanh_zero]
    subst z
    exact ⟨1, by simp [hrad]⟩
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hwlt : ‖w‖ < 1 := by
    rw [← sq_lt_sq₀ hwpos.le zero_le_one, hnorm, one_pow]
    exact z.property
  have hrad : Real.tanh (harrisBallRadius z) = ‖w‖ := by
    rw [harrisBallRadius, ← hnorm, Real.sqrt_sq hwpos.le]
    exact Real.tanh_artanh ⟨by linarith, hwlt⟩
  let x : E := (‖w‖ : ℂ)⁻¹ • w
  have hx : ‖x‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_of_nonneg hwpos.le, inv_mul_cancel₀ hwpos.ne']
  obtain ⟨U, hU⟩ := exists_unitary_first_column x hx
  refine ⟨⟨positiveCompact U, positiveCompact_mem U⟩, Subtype.ext ?_⟩
  change (positiveCompact (d := d) U •
    (harrisBallBoost I d r (harrisBallRadius z) • harrisBallOrigin m)).val = z.val
  rw [positiveCompact_smul_val, harrisBallBoost_smul_origin_val, hrad]
  have hs : Pi.single (0 : Fin m) (‖w‖ : ℂ) =
      (‖w‖ : ℂ) • Pi.single (0 : Fin m) (1 : ℂ) := by
    simp [← Pi.single_smul']
  rw [hs, mulVec_smul, hU]
  change (‖w‖ : ℂ) • ((‖w‖ : ℂ)⁻¹ • z.val) = z.val
  rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hwpos.ne'), one_smul]

/-- The section is a compact translate of the boost on both sides. -/
theorem exists_harrisBallSection_eq_compact_mul_boost_mul_compact (z : B) :
    ∃ k₁ k₂ : K, harrisBallSection I d z =
      (k₁ : G) * harrisBallBoost I d r (harrisBallRadius z) * (k₂ : G) := by
  obtain ⟨k₁, hk₁⟩ := exists_harrisCompact_smul_boost_origin (I := I) (d := d) z
  let g : G := (k₁ : G) * harrisBallBoost I d r (harrisBallRadius z)
  have hg : g • harrisBallOrigin m = z := by simpa only [g, mul_smul] using hk₁
  have h : g⁻¹ * harrisBallSection I d z ∈ K := by
    rw [harrisUnitaryCompact_eq_ballStabilizer, MulAction.mem_stabilizer_iff, mul_smul,
      harrisBallSection_smul_origin, ← hg, inv_smul_smul]
  exact ⟨k₁, ⟨_, h⟩, (mul_inv_cancel_left g (harrisBallSection I d z)).symm⟩

end Langlands.Shimura
