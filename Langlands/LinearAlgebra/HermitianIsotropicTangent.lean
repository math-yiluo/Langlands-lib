import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-! # The real tangent space of a Hermitian isotropic line -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Langlands.HermitianIsotropicTangent

open Matrix
open scoped Matrix

variable {ι : Type*} [Fintype ι]

local notation "V" => (ι → ℂ)
local notation "Mat" => Matrix ι ι ℂ

/-- The Hermitian pairing, conjugate linear in the first variable,
given by the matrix `J`. -/
def pairing (J : Mat) (x y : V) : ℂ := star x ⬝ᵥ (J *ᵥ y)

theorem pairing_conj {J : Mat} (hJ : Jᴴ = J) (x y : V) :
    star (pairing J x y) = pairing J y x := by
  unfold pairing
  rw [← Matrix.star_dotProduct, Matrix.star_mulVec, hJ, ← Matrix.dotProduct_mulVec]

/-- Real part of the linear functional given by pairing with an
isotropic vector in the first variable. -/
def normalFunctional (J : Mat) (u : V) : V →ₗ[ℝ] ℝ where
  toFun x := (pairing J u x).re
  map_add' x y := by simp [pairing, Matrix.mulVec_add, dotProduct_add]
  map_smul' t x := by
    change (star u ⬝ᵥ (J *ᵥ (t • x))).re = t * (pairing J u x).re
    rw [Matrix.mulVec_smul, dotProduct_smul]
    exact Complex.reLm.map_smul t (pairing J u x)

/-- Evaluating a skew-adjoint infinitesimal motion at an isotropic
vector gives a tangent direction to the null cone. -/
theorem normalFunctional_mulVec_eq_zero {J X : Mat} (hJ : Jᴴ = J)
    (hX : Xᴴ * J + J * X = 0) (u : V) :
    normalFunctional J u (X *ᵥ u) = 0 := by
  have h : pairing J (X *ᵥ u) u + pairing J u (X *ᵥ u) = 0 := by
    simp only [pairing, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    rw [← add_dotProduct, ← Matrix.vecMul_add, hX, Matrix.vecMul_zero, zero_dotProduct]
  rw [← pairing_conj hJ u (X *ᵥ u)] at h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hre
  change (pairing J u (X *ᵥ u)).re = 0
  linarith

/-- Every real tangent to the null cone is the value of a skew-adjoint
matrix at the given vector. A companion vector paired to one supplies
an explicit rank-two construction. -/
theorem exists_skew_mulVec_eq_of_normalFunctional_eq_zero {J : Mat} (hJ : Jᴴ = J)
    {u w : V} (hw : pairing J w u = 1) {x : V} (hx : normalFunctional J u x = 0) :
    ∃ X : Mat, Xᴴ * J + J * X = 0 ∧ X *ᵥ u = x := by
  let z := pairing J u x
  let B : Mat := vecMulVec x (star w) - vecMulVec w (star x) - z • vecMulVec w (star w)
  have hz : star z = -z := by
    change z.re = 0 at hx
    apply Complex.ext
    · simp [Complex.star_def, hx]
    · simp [Complex.star_def]
  have hB : Bᴴ = -B := by
    simp only [B, Matrix.conjTranspose_sub, Matrix.conjTranspose_vecMulVec, star_star,
      Matrix.conjTranspose_smul, hz, neg_smul]
    abel
  refine ⟨B * J, ?_, ?_⟩
  · simp only [Matrix.conjTranspose_mul, hJ, hB, mul_neg, neg_mul, Matrix.mul_assoc,
      neg_add_cancel]
  · rw [← Matrix.mulVec_mulVec]
    change B *ᵥ (J *ᵥ u) = x
    rw [show B = vecMulVec x (star w) - vecMulVec w (star x) -
        z • vecMulVec w (star w) from rfl, Matrix.sub_mulVec, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec,
      Matrix.vecMulVec_mulVec]
    simp only [IsCentralScalar.op_smul_eq_smul]
    change (pairing J w u) • x - (pairing J x u) • w -
      z • ((pairing J w u) • w) = x
    rw [hw, ← pairing_conj hJ u x, hz, one_smul, one_smul, neg_smul]
    abel

/-- A Hermitian similitude scales the pairing by its real multiplier. -/
theorem pairing_mulVec {J P : Mat} {q : ℝ} (hP : Pᴴ * J * P = (q : ℂ) • J)
    (x y : V) :
    pairing J (P *ᵥ x) (P *ᵥ y) = (q : ℂ) * pairing J x y := by
  simp only [pairing, Matrix.star_mulVec, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul]
  rw [← Matrix.mul_assoc, hP, Matrix.vecMul_smul, smul_dotProduct, smul_eq_mul]

/-- The real infinitesimal null direction normal to the cone has the
similitude multiplier when the null vector is fixed. -/
theorem normalFunctional_mulVec_of_fixed {J P : Mat} {q : ℝ}
    (hP : Pᴴ * J * P = (q : ℂ) • J) {u : V} (hu : P *ᵥ u = u) (x : V) :
    normalFunctional J u (P *ᵥ x) = q * normalFunctional J u x := by
  have h := pairing_mulVec hP u x
  rw [hu] at h
  change (pairing J u (P *ᵥ x)).re = q * (pairing J u x).re
  simp [h, Complex.mul_re]

/-- The real null-cone tangent hyperplane at the chosen vector. -/
abbrev hyperplane (J : Mat) (u : V) : Submodule ℝ V := (normalFunctional J u).ker

/-- The part of the complex line in the real tangent hyperplane.
For an isotropic vector, this has the full complex line as its image. -/
def line (J : Mat) (u : V) : Submodule ℝ (hyperplane J u) :=
  ((ℂ ∙ u).restrictScalars ℝ).comap (hyperplane J u).subtype

/-- Quotient of the real tangent hyperplane by the complex line. -/
abbrev Tangent (J : Mat) (u : V) := hyperplane J u ⧸ line J u

private abbrev realAction (P : Mat) : V →ₗ[ℝ] V := P.mulVecLin.restrictScalars ℝ

private theorem hyperplane_invariant {J P : Mat} {q : ℝ}
    (hP : Pᴴ * J * P = (q : ℂ) • J) {u : V} (hu : P *ᵥ u = u) :
    hyperplane J u ≤ (hyperplane J u).comap (realAction P) := by
  intro x hx
  change normalFunctional J u (P *ᵥ x) = 0
  rw [normalFunctional_mulVec_of_fixed hP hu, show normalFunctional J u x = 0 from hx, mul_zero]

private theorem mulVec_eq_self_of_mem_span {P : Mat} {u x : V}
    (hu : P *ᵥ u = u) (hx : x ∈ ℂ ∙ u) : P *ᵥ x = x := by
  obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [Matrix.mulVec_smul, hu]

private theorem line_invariant {J P : Mat} {q : ℝ}
    (hP : Pᴴ * J * P = (q : ℂ) • J) {u : V} (hu : P *ᵥ u = u) :
    line J u ≤ (line J u).comap ((realAction P).restrict (hyperplane_invariant hP hu)) := by
  intro x hx
  change P *ᵥ x.val ∈ ℂ ∙ u
  have hx' : x.val ∈ ℂ ∙ u := hx
  rwa [mulVec_eq_self_of_mem_span hu hx']

/-- The tangent action of a similitude that fixes the chosen vector. -/
def tangentAction {J P : Mat} {q : ℝ}
    (hP : Pᴴ * J * P = (q : ℂ) • J) {u : V} (hu : P *ᵥ u = u) :
    Tangent J u →ₗ[ℝ] Tangent J u :=
  (line J u).mapQ (line J u) ((realAction P).restrict (hyperplane_invariant hP hu))
    (line_invariant hP hu)

theorem tangentAction_mk {J P : Mat} {q : ℝ}
    (hP : Pᴴ * J * P = (q : ℂ) • J) {u : V} (hu : P *ᵥ u = u)
    (x : hyperplane J u) :
    tangentAction hP hu ((line J u).mkQ x) =
      (line J u).mkQ ⟨P *ᵥ x.val, hyperplane_invariant hP hu x.property⟩ := rfl

section Determinant

variable [DecidableEq ι]

private theorem det_realAction_eq {J P : Mat} (hJ : J.det ≠ 0) {q : ℝ}
    (hP : Pᴴ * J * P = (q : ℂ) • J) :
    (realAction P).det = |q| ^ Fintype.card ι := by
  have h := congrArg Matrix.det hP
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_smul] at h
  have hdet : P.det * star P.det = (q : ℂ) ^ Fintype.card ι := by
    apply mul_right_cancel₀ hJ
    rw [← h]
    ac_rfl
  have hnorm := congrArg norm hdet
  rw [Complex.norm_mul, Complex.star_def, Complex.norm_conj, Complex.norm_pow,
    Complex.norm_real, ← pow_two] at hnorm
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  change ‖(Matrix.toLin' P).det‖ ^ 2 = _
  rwa [LinearMap.det_toLin']

/-- The absolute real determinant of the tangent action follows from two
invariant quotients. The real normal line has multiplier `q`, and the
complex line in the tangent hyperplane is fixed. -/
theorem abs_det_tangentAction_mul_abs {J P : Mat} (hJ : Jᴴ = J) (hJdet : J.det ≠ 0)
    {q : ℝ} (hP : Pᴴ * J * P = (q : ℂ) • J) {u w : V} (hw : pairing J w u = 1)
    (hu : P *ᵥ u = u) :
    |(tangentAction hP hu).det| * |q| = |q| ^ Fintype.card ι := by
  let H := hyperplane J u
  let L : Submodule ℝ H := line J u
  let f := realAction P
  let hH : H ≤ H.comap f := hyperplane_invariant hP hu
  let fH : H →ₗ[ℝ] H := f.restrict hH
  let hL : L ≤ L.comap fH := line_invariant hP hu
  let fL : L →ₗ[ℝ] L := fH.restrict hL
  let : Module.Free ℝ L := Module.Free.of_divisionRing ℝ L
  let : Module.Finite ℝ L := inferInstanceAs (Module.Finite ℝ (line J u))
  let : Module.Free ℝ (H ⧸ L) := Module.Free.of_divisionRing ℝ (H ⧸ L)
  let N := normalFunctional J u
  have hNw : N w = 1 := by
    have hc := pairing_conj hJ w u
    rw [hw, star_one] at hc
    change (pairing J u w).re = 1
    rw [← hc]
    exact Complex.one_re
  have hN : Function.Surjective N := fun t => ⟨t • w, by rw [map_smul, hNw, smul_eq_mul, mul_one]⟩
  let e := N.quotKerEquivOfSurjective hN
  have he (x : V) : e.symm (N x) = H.mkQ x := N.quotKerEquivOfSurjective_symm_apply hN x
  have hconj : e.toLinearMap ∘ₗ H.mapQ H f hH ∘ₗ e.symm.toLinearMap =
      LinearMap.mulLeft ℝ q := by
    apply LinearMap.ext
    intro t
    obtain ⟨x, rfl⟩ := hN t
    change e (H.mapQ H f hH (e.symm (N x))) = q * N x
    rw [he]
    change e (H.mkQ (f x)) = _
    rw [← he, e.apply_symm_apply]
    exact normalFunctional_mulVec_of_fixed hP hu x
  have hdetNormal : (H.mapQ H f hH).det = q := by
    rw [← LinearMap.det_conj _ e, hconj, LinearMap.det_mulLeft]
  have hfix : fL = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    exact mulVec_eq_self_of_mem_span hu x.property
  have hdetH : fH.det = (tangentAction hP hu).det := by
    have hsplit := LinearMap.det_eq_det_mul_det L fH hL
    change fH.det = LinearMap.det (M := ↥L) fL * (tangentAction hP hu).det at hsplit
    rw [hfix, LinearMap.det_id, one_mul] at hsplit
    exact hsplit
  have hdet : (tangentAction hP hu).det * q = |q| ^ Fintype.card ι := calc
    _ = fH.det * (H.mapQ H f hH).det := congrArg₂ (· * ·) hdetH.symm hdetNormal.symm
    _ = f.det := (LinearMap.det_eq_det_mul_det H f hH).symm
    _ = _ := det_realAction_eq hJdet hP
  simpa only [abs_mul, abs_pow, abs_abs] using congrArg abs hdet

end Determinant

end Langlands.HermitianIsotropicTangent
