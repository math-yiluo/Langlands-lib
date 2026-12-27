import Langlands.Endoscopy.Real.ProductRealRotationOriented

/-! # The dual centralizer for distinct absolute weights -/

noncomputable section
set_option autoImplicit false
open Matrix Langlands.QuadraticForm
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock

open Weil.Archimedean TorusCocycle

variable {s : Shape} {e : Index s → ℤ} {A : PlaneMatrix (Index s)}

/-- The exponent of a single axis on the quotient by real scalars. -/
def axisWeight (e : Index s → ℤ) (i : Signed s) : ℤ := if i.2 then -e i.1 else e i.1

private theorem scale_axis (e : Index s → ℤ) (z : ComplexWeil) (i : Signed s) :
    axisValue (((ofWeights e).corrected i.1).res z) i.2 =
      Circle.toUnits (CircleCocycle.ratio z ^ axisWeight e i) := by
  rw [corrected_ofWeights]
  cases h : i.2 <;> apply Units.ext <;> simp [axisValue, axisWeight, h]

variable (hc : ∀ w, weilAction (ofWeights e).corrected w * A = A * weilAction (ofWeights e).corrected w)

include hc in
theorem weight_eq_of_ne_zero {i j : Signed s} (h : A i j ≠ 0) : axisWeight e i = axisWeight e j := by
  apply zpow_separate
  intro z
  obtain ⟨v,rfl⟩ := CircleCocycle.ratio_surjective z
  have hv := hc (RealWeil.ofComplex v)
  rw [weilAction_complex, axisDiagonal] at hv
  have ht := congrArg (fun B : PlaneMatrix (Index s) => B i j) hv
  simp only [diagonal_mul, mul_diagonal, scale_axis] at ht
  rw [mul_comm (A i j)] at ht
  exact Circle.ext (mul_right_cancel₀ h ht)

variable (he : Function.Injective (Int.natAbs ∘ e))

include hc he in
private theorem off_plane {i j : Index s} (h : i ≠ j) (a b : Bool) : A (i,a) (j,b) = 0 := by
  by_contra hn
  apply h
  apply he
  have hw := congrArg Int.natAbs (weight_eq_of_ne_zero hc hn)
  cases a <;> cases b <;> simpa [axisWeight] using hw

private def planeBlock (A : PlaneMatrix (Index s)) (i : Index s) : Matrix Bool Bool ℂ :=
  A.submatrix (fun a => (i,a)) (fun a => (i,a))

include hc he in
private theorem det_planes : A.det = ∏ i, (planeBlock A i).det := by
  have h : A = (Matrix.blockDiagonal (planeBlock A)).submatrix
      (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    change _ = if i = j then A (i,a) (i,b) else 0
    by_cases hij : i = j
    · subst j; simp
    · exact (off_plane hc he hij a b).trans (ite_eq_right hij).symm
  conv => lhs; rw [h, det_submatrix_equiv_self, det_blockDiagonal]

include hc in
private theorem plane_swap (i : Index s) (b : Bool) : A (i,true) (i,b) = A (i,false) (i,!b) := by
  have h := hc RealWeil.j
  rw [weilAction_j] at h
  have hu := congrArg (fun B : PlaneMatrix (Index s) => B (i,false) (i,b)) h
  rw [axisForm_mul, mul_axisForm] at hu
  exact hu

include hc in
private theorem det_plane (i : Index s) :
    (planeBlock A i).det = A (i,false) (i,false) ^ 2 - A (i,false) (i,true) ^ 2 := by
  rw [← det_submatrix_equiv_self finTwoEquiv, det_fin_two]
  change A (i,false) (i,false) * A (i,true) (i,true) -
    A (i,false) (i,true) * A (i,true) (i,false) = _
  rw [plane_swap hc i true, plane_swap hc i false, sq, sq]
  rfl

variable (ha : A ∈ properMatrices (axisForm (Index s)))

include hc he ha in
private theorem plane_norm (i : Index s) :
    A (i,false) (i,false) ^ 2 + A (i,false) (i,true) ^ 2 = 1 := by
  have hj := hc RealWeil.j
  rw [weilAction_j] at hj
  have ho : Aᵀ * A = 1 := by
    have h : Aᵀ * axisForm (Index s) * A = axisForm (Index s) := ha.1
    rw [mul_assoc, hj, ← mul_assoc] at h
    have h' := congrArg (· * axisForm (Index s)) h
    rwa [mul_assoc, axisForm_square, mul_one] at h'
  have h := congrArg (fun B : PlaneMatrix (Index s) => B (i,false) (i,false)) ho
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at h
  · simpa only [Fintype.sum_bool, transpose_apply, plane_swap hc i false, Bool.not_false,
      ← sq, add_comm] using h
  · intro j _ hj
    simp [off_plane hc he hj]

include hc he ha in
private theorem det_plane_nonzero {i : Index s} (hi : e i ≠ 0) : (planeBlock A i).det = 1 := by
  have h : A (i,false) (i,true) = 0 := by
    by_contra hn
    have h' : e i = - e i := weight_eq_of_ne_zero hc hn
    omega
  rw [det_plane hc, ← plane_norm hc he ha i, h]
  ring

include hc he ha in
private theorem no_exchange (i : Index s) : A (i,false) (i,true) = 0 := by
  have hd : (planeBlock A i).det = 1 := by
    by_cases hi : e i = 0
    · have h := ha.2
      rw [det_planes hc he, Finset.prod_eq_single_of_mem i (Finset.mem_univ i)] at h
      · exact h
      · intro j _ hj
        apply det_plane_nonzero hc he ha
        intro hz
        exact hj (he (by simp [hi,hz]))
    · exact det_plane_nonzero hc he ha hi
  rw [det_plane hc] at hd
  have h : A (i,false) (i,true) ^ 2 = 0 := by linear_combination (plane_norm hc he ha i - hd) / 2
  exact sq_eq_zero_iff.mp h

include hc he ha in
theorem centralizing_matrix_signs : ∃ u, A = signElement u := by
  let u : Index s → ℤˣ := fun i => if A (i,false) (i,false) = 1 then 1 else -1
  have hd (i : Index s) : A (i,false) (i,false) = ((u i : ℤ) : ℂ) := by
    have h := plane_norm hc he ha i
    rw [no_exchange hc he ha, zero_pow (by decide : 2 ≠ 0), add_zero] at h
    rcases sq_eq_one_iff.mp h with h|h <;> norm_num [u,h]
  refine ⟨u,?_⟩
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : i = j
  · subst j
    cases a <;> cases b <;>
      simp [signElement, plane_swap hc, no_exchange hc he ha, hd]
  · simp [signElement, h, off_plane hc he h]

open EvenOrthogonal (dual)

variable {m : ℕ} (hn : s.NO = 2 * (m + 1)) {χ : RealWeil →* ℤˣ}
  {φ : OrthogonalSection m χ} {f : EllipticLift m χ} (hf : IsEllipticLift f)

private theorem conj_centralizes {g : dual m}
    (hg : ∀ w, dualMatrix hn g * fullMatrix hn (φ.toFull w) =
      weilAction (ofWeights e).corrected w * dualMatrix hn g) (y : φ.dualCentralizer)
    (w : RealWeil) :
    weilAction (ofWeights e).corrected w * dualMatrix hn (g * y.val * g⁻¹) =
      dualMatrix hn (g * y.val * g⁻¹) * weilAction (ofWeights e).corrected w := by
  have hy := (SetLike.ext_iff.mp ((orthogonalSection m χ).2 φ).1 y.val).mp y.property
  rw [specialParameterCentralizer, fullParameterCentralizer,
    Subgroup.mem_comap, Subgroup.mem_centralizer_iff, Set.forall_mem_range] at hy
  have h : fullMatrix hn (φ.toFull w) * dualMatrix hn y.val =
      dualMatrix hn y.val * fullMatrix hn (φ.toFull w) := by
    change _ * fullMatrix hn y.val.val = fullMatrix hn y.val.val * _
    rw [← map_mul, ← map_mul]
    exact congrArg (fullMatrix hn) (hy w)
  apply ((Group.isUnit g).map (dualMatrix hn)).mul_right_cancel
  rw [mul_assoc, ← map_mul, inv_mul_cancel_right, mul_assoc (dualMatrix hn _),
    ← hg, ← mul_assoc (dualMatrix hn _), ← map_mul, inv_mul_cancel_right, map_mul,
    ← mul_assoc, ← hg, mul_assoc, h, mul_assoc]

include he in
/-- With distinct absolute exponents the signs exhaust the centralizer, transported by
the same element of the dual group that realizes the oriented spectrum. -/
theorem parameter_signs (ho : OrientedSpectrum φ e) :
    ∃ (g : dual m) (E : PairSigns m ≃* φ.dualCentralizer),
      (∀ w, dualMatrix hn g * fullMatrix hn (φ.toFull w) =
        weilAction (ofWeights e).corrected w * dualMatrix hn g) ∧
      ∀ u, (E u).val = g⁻¹ * dualSigns hf u * g := by
  obtain ⟨g,hg,hm⟩ := oriented_signs hn hf ho
  let c := (MulAut.conj g⁻¹).toMonoidHom.comp (dualSigns hf)
  have hc (u) : c u = g⁻¹ * dualSigns hf u * g := by
    change g⁻¹ * dualSigns hf u * (g⁻¹)⁻¹ = _
    rw [inv_inv]
  let d := c.codRestrict φ.dualCentralizer (fun u => (hc u).symm ▸ hm u)
  have hd : Function.Bijective d := by
    constructor
    · intro u v h
      exact dualSigns_injective hn hf ((MulAut.conj g⁻¹).injective (congrArg Subtype.val h))
    · intro y
      have ha : dualMatrix hn (g * y.val * g⁻¹) ∈ properMatrices (axisForm (Index s)) := by
        rw [← range_dualMatrix hn]
        exact ⟨_,rfl⟩
      obtain ⟨v,hv⟩ := centralizing_matrix_signs (conj_centralizes hn hg y) he ha
      let u : PairSigns m := v ∘ chamberOrder hn
      have hu : chamberSigns hn u = v := by funext i; simp [u,chamberSigns]
      rw [← hu, ← dualMatrix_signs hn hf] at hv
      have h : g * y.val * g⁻¹ = dualSigns hf u := Subtype.ext (fullMatrix_injective hn hv)
      refine ⟨u,Subtype.ext ?_⟩
      change c u = y.val
      rw [hc, ← h]
      group
  exact ⟨g,MulEquiv.ofBijective d hd,hg,hc⟩

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock
