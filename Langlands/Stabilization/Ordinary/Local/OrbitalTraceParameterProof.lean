import Langlands.Stabilization.Ordinary.Local.OrbitalTraceParameter
import Langlands.GroupScheme.Rational.CompactMatrixIntegrality
import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.SpecMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Trace invariance under geometric conjugacy and Jordan decomposition -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.Stabilization.Geometric Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

private theorem trace_extension {K L : Type} [Field K] [Field L] (f : K →+* L)
    {G : GroupScheme (Spec (CommRingCat.of K))} {n : ℕ}
    (ρ : MatrixRepresentation G (Fin n)) (x : rationalPoints G) :
    f (Matrix.trace (ρ.rationalMatrix x : Matrix (Fin n) (Fin n) K)) =
    let b := Spec.map (CommRingCat.ofHom f)
    Matrix.trace ((ρ.baseChange b).rationalMatrix (baseChangeSectionHom b G x) :
      Matrix (Fin n) (Fin n) L) := by
  rw [AddMonoidHom.map_trace]
  exact congrArg Matrix.trace (ρ.rationalMatrix_baseChangeSectionHom (CommRingCat.ofHom f) x).symm

private theorem trace_geometric {K : Type} [Field K] [CharZero K] (C : Component K) {n : ℕ}
    (ρ : MatrixRepresentation C.G (Fin n)) (x y : C.points)
    (h : geometricConjugate (Iso.refl C.G) x y) :
    Matrix.trace (ρ.rationalMatrix y : Matrix (Fin n) (Fin n) K) =
      Matrix.trace (ρ.rationalMatrix x : Matrix (Fin n) (Fin n) K) := by
  let f := CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))
  let b := Spec.map f
  let B := baseChangeSectionHom b C.G
  obtain ⟨w, hw⟩ := h
  change w⁻¹ * B x * (rationalPoints.map ((GroupScheme.baseChange b).map (𝟙 C.G)) w) = B y at hw
  simp only [(GroupScheme.baseChange b).map_id, rationalPoints.map_apply,
    Grp.id_hom_hom, Category.comp_id] at hw
  apply (algebraMap K (AlgebraicClosure K)).injective
  rw [trace_extension, trace_extension]
  let τ := (ρ.baseChange b).rationalMatrix
  change Matrix.trace (τ (B y) : Matrix (Fin n) (Fin n) (AlgebraicClosure K)) =
    Matrix.trace (τ (B x) : Matrix (Fin n) (Fin n) (AlgebraicClosure K))
  simp only [← hw, map_mul, map_inv, Units.val_mul]
  exact Matrix.trace_units_conj' _ _

private theorem trace_semisimple {K : Type} [Field K] [CharZero K] (C : Component K) {n : ℕ}
    (ρ : MatrixRepresentation C.G (Fin n)) (x s : C.points) (h : C.HasSemisimplePart x s) :
    Matrix.trace (ρ.rationalMatrix x : Matrix (Fin n) (Fin n) K) =
      Matrix.trace (ρ.rationalMatrix s : Matrix (Fin n) (Fin n) K) := by
  obtain ⟨_, u, hu, hsu, rfl⟩ := h
  have hcomm := (hsu.map ρ.rationalMatrix).map (Units.coeHom _)
  have hn := (hcomm.sub_right (Commute.one_right _)).isNilpotent_mul_left (hu n ρ)
  have ht := (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero
  simpa only [Units.coeHom_apply, mul_sub, mul_one, Matrix.trace_sub, sub_eq_zero,
    map_mul, Units.val_mul] using ht

theorem orbitalTraceParameter : OrbitalTraceParameterStatement.{s} := by
  intro K _ _ _ _ C J n ρ
  have := C.reductive.isAffineHom
  have := isAffine_of_isAffineHom C.G.X.hom
  refine ⟨continuous_pi fun j => ?_, fun x y h => funext fun j =>
    trace_geometric C (ρ j) x y h, fun x t h => funext fun j =>
    trace_semisimple C (ρ j) x t h, ?_, ?_⟩
  · exact continuous_finsetSum Finset.univ fun i _ => (ρ j).continuous_rationalMatrix_entry i i
  · intro x y
    funext j
    simp only [orbitalTraces, map_mul, map_inv, Units.val_mul]
    exact Matrix.trace_units_conj' _ _
  · intro z hz x
    funext j
    simp only [orbitalTraces, map_mul, hz, one_mul]

end Langlands.Stabilization.Ordinary.Local
