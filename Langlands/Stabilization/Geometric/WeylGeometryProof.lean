import Langlands.Stabilization.Geometric.WeylGeometry
import Langlands.Stabilization.Geometric.Descent.OrbitAdmissibility
import Langlands.Stabilization.Geometric.KGroupCentreHeight
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability
import Langlands.GroupScheme.Rational.CompactMatrixIntegrality
import Langlands.GroupScheme.Rational.SubquotientSpectralIntegrality
import Langlands.BaseChange.WeylDiscriminantTopology
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! # Regularity and Jordan invariance of generalized Weyl polynomials -/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.Global
open scoped Classical CategoryTheory.MonObj Matrix

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

variable {k : Type u} [Field k] [CharZero k]

private theorem charpoly_add_nilpotent {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {A N : Module.End k V} (h : Commute A N)
    (hn : IsNilpotent N) : (A + N).charpoly = A.charpoly := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Polynomial.finite_setOfPred_isRoot
    (LinearMap.charpoly_monic A).ne_zero).infinite_compl.mono ?_
  intro t ht
  change A.charpoly.eval t ≠ 0 at ht
  change (A + N).charpoly.eval t = A.charpoly.eval t
  rw [LinearMap.eval_charpoly] at ht
  rw [LinearMap.eval_charpoly, LinearMap.eval_charpoly, ← sub_sub]
  let M : Module.End k V := algebraMap k _ t - A
  have hu : IsUnit M := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht)
  have hc : Commute M N := Commute.sub_left (Algebra.commutes t N) h
  have hi : Commute (↑hu.unit⁻¹ : Module.End k V) N := by
    apply Commute.units_inv_left
    rw [hu.unit_spec]
    exact hc
  let B := (↑hu.unit⁻¹ : Module.End k V) * N
  have hb : IsNilpotent B := hi.isNilpotent_mul_left hn
  have hd := LinearMap.eval_charpoly B 1
  rw [hb.charpoly_eq_X_pow_finrank, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    map_one] at hd
  have hfac : M - N = M * (1 - B) := by
    unfold B
    rw [mul_sub, mul_one, ← mul_assoc, hu.mul_val_inv, one_mul]
  change LinearMap.det (M - N) = LinearMap.det M
  rw [hfac, map_mul, ← hd, mul_one]

private theorem charpoly_shift_mul_unipotent {n : ℕ} {A U : Matrix (Fin n) (Fin n) k}
    (h : Commute A U) (hu : IsNilpotent (U - 1)) :
    (A * U - 1).charpoly = (A - 1).charpoly := by
  have hc := h.sub_right (Commute.one_right A)
  have hn := hc.isNilpotent_mul_left hu
  have hN : Commute (A - 1) (A * (U - 1)) :=
    ((Commute.refl A).mul_right hc).sub_left (Commute.one_left _)
  have he : A * U - 1 = (A - 1) + A * (U - 1) := by rw [mul_sub, mul_one]; abel
  rw [he, ← Matrix.charpoly_toLin', ← Matrix.charpoly_toLin', map_add]
  exact charpoly_add_nilpotent (hN.map Matrix.toLinAlgEquiv')
    (hn.map Matrix.toLinAlgEquiv')

set_option maxRecDepth 3000
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem weylPolynomial_matrix (C : Component k) (x : C.points) :
    letI := C.reductive.isAffineHom
    letI := C.reductive.smooth
    let ρ := Lie.adjointRepresentation (Lie.finiteCoordinates C.G)
    weylPolynomial C.reductive x = ((ρ.rationalMatrix x).val - 1).charpoly := by
  let := C.reductive.isAffineHom
  let := C.reductive.smooth
  let c := Lie.finiteCoordinates C.G
  let R := CommAlgCat.of (CommRingCat.of k) k
  let e : Additive (lieKernel C.G k) ≃ₗ[k] (Fin _ → k) := c.equiv R
  have hx : MatrixRepresentation.rationalAffinePoint x = toUnit _ ≫ x := by
    unfold MatrixRepresentation.rationalAffinePoint
    congr 1
    apply toUnit_unique
  dsimp only
  unfold weylPolynomial
  rw [← e.charpoly_conj, ← Matrix.charpoly_toLin']
  congr 1
  apply LinearMap.ext
  intro v
  obtain ⟨X, rfl⟩ := e.surjective v
  have he (U V : Additive (lieKernel C.G k)) : e (U - V) = e U - e V :=
    e.toLinearMap.map_sub U V
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply, LinearMap.sub_apply,
    Module.End.one_apply, he, Matrix.toLin'_apply, Matrix.sub_mulVec,
    Matrix.one_mulVec, MatrixRepresentation.rationalMatrix_eq_affineMatrix, hx]
  exact congrArg (· - e X) (Lie.adjointRepresentation_affineAction c R (toUnit _ ≫ x) X).symm

theorem Component.weylPolynomial_semisimplePart (C : Component k) {x s : C.points}
    (h : C.HasSemisimplePart x s) :
    weylPolynomial C.reductive x = weylPolynomial C.reductive s := by
  let := C.reductive.isAffineHom
  let := C.reductive.smooth
  let ρ := Lie.adjointRepresentation (Lie.finiteCoordinates C.G)
  obtain ⟨_, u, hu, hc, rfl⟩ := h
  rw [weylPolynomial_matrix, weylPolynomial_matrix, map_mul, Units.val_mul]
  have hm : Commute (ρ.rationalMatrix s).val (ρ.rationalMatrix u).val :=
    congrArg Units.val (hc.map ρ.rationalMatrix).eq
  exact charpoly_shift_mul_unipotent hm (hu _ ρ)

theorem Component.continuous_weylPolynomial_coeff [TopologicalSpace k] [IsTopologicalRing k]
    (C : Component k) (n : ℕ) :
    letI := C.pointTopology
    Continuous (fun x : C.points => (weylPolynomial C.reductive x).coeff n) := by
  let := C.reductive.isAffineHom
  let := C.reductive.smooth
  let := isAffine_of_isAffineHom C.G.X.hom
  let := C.pointTopology
  let ρ := Lie.adjointRepresentation (Lie.finiteCoordinates C.G)
  let d := Module.finrank k (Additive (lieKernel C.G k))
  have hc : Continuous (fun x : C.points => (ρ.rationalMatrix x : Matrix (Fin d) (Fin d) k)) :=
    continuous_matrix (fun i j => ρ.continuous_rationalMatrix_entry i j)
  simp only [weylPolynomial_matrix]
  have hh := hc.sub (continuous_const (y := (1 : Matrix (Fin d) (Fin d) k)))
  exact (Langlands.BaseChange.continuous_matrix_charpoly_coeff n).comp hh

theorem GlobalCentralTorus.weylRegularity {F : Type u} [Field F] [NumberField F]
    {G : GlobalKGroup F} (Z : GlobalCentralTorus G) (S : Finset (Place F)) :
    Z.WeylRegularity S := by
  let : ∀ (v : S) (i : (G.localGroup v.val).Index),
      TopologicalSpace ((G.localGroup v.val).component i).points :=
    fun v i => ((G.localGroup v.val).component i).pointTopology
  let : ∀ j, TopologicalSpace (G.ComponentPoints S j) :=
    fun j => inferInstanceAs (TopologicalSpace
      (∀ v : S, ((G.localGroup v.val).component (j v)).points))
  constructor
  · intro w
    apply continuous_sigma
    intro j
    apply continuous_pi
    intro n
    let C := (G.localGroup w.val).component (j w)
    have hc : Continuous (fun y : Z.domain S j => y.val w) :=
      (continuous_apply w).comp continuous_subtype_val
    simp only [Function.comp_apply, GeometricTests.forgetHeight, GlobalKGroup.weylCoefficients,
      GlobalKGroup.weylTuple, Polynomial.coeff_map]
    exact (AtPlace.continuous_equiv w.val).comp
      ((C.continuous_weylPolynomial_coeff n).comp hc)
  · intro y t
    apply GlobalCentralTorus.weylTuple_of_mem_orbit (Z := Z) (H := fun _ => ⊤)
      (j := y.1) (x := y.2.val)
    exact ⟨t, 1, by simp⟩

theorem weylGeometry : WeylGeometryStatement.{u} := by
  constructor
  · intro K _ _ C
    exact ⟨fun _ _ => C.weylPolynomial_semisimplePart,
      fun {_} {_} => C.continuous_weylPolynomial_coeff⟩
  · intro F _ _ G Z S
    exact Z.weylRegularity S

end Langlands.Stabilization.Geometric
