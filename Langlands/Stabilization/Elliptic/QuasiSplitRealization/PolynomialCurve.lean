import Langlands.Stabilization.Elliptic.DualModel.Tangent
import Langlands.Stabilization.Elliptic.DualModel

/-! # Polynomial root subgroups in different matrix representations -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter Langlands.AlgebraicGeometry.PointTopology
open Langlands.Stabilization.Elliptic.DualModelConstruction

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Elliptic.QuasiSplitRealization

variable {G : GroupScheme (Spec (CommRingCat.of ℂ))}

/-- An additive family of points of a complex group scheme coming from one point over `ℂ[X]`. -/
def PolynomialSubgroup (u : ℂ → rationalPoints G) : Prop :=
  (∀ r s, u (r + s) = u r * u s) ∧
    ∃ x : Lie.AffinePoints G (Polynomial ℂ), ∀ r : ℂ,
      (algSpec (CommRingCat.of ℂ)).map (CommAlgCat.ofHom (Polynomial.aeval r)).op ≫ x =
        rationalPointEquiv ℂ G.X (u r)

variable {n : Type} [Fintype n] [DecidableEq n] (ρ : MatrixRepresentation G n)

/-- Evaluation of the polynomial point commutes with taking its matrix. -/
theorem polyCurve_of_polynomialSubgroup {u : ℂ → rationalPoints G} (hu : PolynomialSubgroup u) :
    PolyCurve (ρ.rationalMatrix ∘ u) := by
  obtain ⟨hadd, x, hx⟩ := hu
  refine ⟨fun r s => by simp only [Function.comp_apply, hadd, map_mul], fun i k => ?_⟩
  refine ⟨(ρ.affineMatrix (CommAlgCat.of ℂ (Polynomial ℂ)) x).val i k, fun r => ?_⟩
  rw [Function.comp_apply, Plancherel.rationalMatrix_eq_affineMatrix, ← hx,
    MatrixRepresentation.affineMatrix_naturality, ← Polynomial.coe_aeval_eq_eval]
  rfl

/-- A closed matrix representation detects polynomial one-parameter subgroups. -/
theorem polynomialSubgroup_of_polyCurve (hρ : IsClosedSubgroup ρ) {u : ℂ → rationalPoints G}
    (hu : PolyCurve (ρ.rationalMatrix ∘ u)) : PolynomialSubgroup u := by
  have : IsClosedImmersion ρ.hom.hom.left := hρ
  have : Mono ρ.hom.hom := Over.mono_of_mono_left _
  have hrange : ∀ r : ℂ, Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom r) hu.toGL ∈
      (ρ.affineMatrix (CommAlgCat.of ℂ ℂ)).range := by
    intro r
    rw [hu.toGL_map]
    exact ⟨_, (Plancherel.rationalMatrix_eq_affineMatrix ρ (u r)).symm⟩
  obtain ⟨x, hx⟩ := polynomial_mem_affineRange ρ hu.toGL hrange
  refine ⟨fun r s => ρ.rationalMatrix_injective ?_, x, fun r => ?_⟩
  · rw [map_mul]
    exact hu.add r s
  · apply affineMatrix_injective ρ (CommAlgCat.of ℂ ℂ)
    rw [MatrixRepresentation.affineMatrix_naturality, hx,
      ← Plancherel.rationalMatrix_eq_affineMatrix]
    refine Eq.trans ?_ (hu.toGL_map r)
    apply Units.ext
    ext i k
    exact congrFun (Polynomial.coe_aeval_eq_eval r) (hu.mat i k)

variable {F : Type} [Field F] {H : GroupScheme (Spec (CommRingCat.of F))}
    (a : Choice F H) (j : TorusDualPoints a →* rationalPoints G)

/-- Root weights described directly in the group scheme, independently of matrix coordinates. -/
def IsPointRoot (x : a.lattice (AlgebraicClosure F)) : Prop :=
  x ≠ 0 ∧ ∃ u : ℂ → rationalPoints G, Function.Injective u ∧ PolynomialSubgroup u ∧
    ∀ z r, j z * u r * (j z)⁻¹ = u ((z (Multiplicative.ofAdd x) : ℂ) * r)

/-- The intrinsic weight condition agrees with the root test in any closed matrix model. -/
theorem isDualRoot_iff (L : MatrixLGroup Gal(AlgebraicClosure F/F))
    (τ : MatrixRepresentation G (Fin L.n)) (hτ : IsClosedSubgroup τ)
    (hr : τ.rationalMatrix.range = L.dual) (x : a.lattice (AlgebraicClosure F)) :
    IsDualRoot a L (τ.rationalMatrix.comp j) x ↔ IsPointRoot a j x := by
  have : IsClosedImmersion τ.hom.hom.left := hτ
  have : Mono τ.hom.hom := Over.mono_of_mono_left _
  constructor
  · rintro ⟨hx, v, hi, hadd, hmem, hpoly, hconj⟩
    rw [← hr] at hmem
    choose u hu using hmem
    have hv : τ.rationalMatrix ∘ u = v := funext hu
    refine ⟨hx, u, fun r s h => hi ?_, polynomialSubgroup_of_polyCurve τ hτ ?_, fun z r => ?_⟩
    · rw [← hu, ← hu, h]
    · rw [hv]
      exact ⟨hadd, hpoly⟩
    · apply τ.rationalMatrix_injective
      rw [map_mul, map_mul, map_inv, hu, hu]
      exact hconj z r
  · rintro ⟨hx, u, hi, hu, hconj⟩
    have hv := polyCurve_of_polynomialSubgroup τ hu
    refine ⟨hx, _, τ.rationalMatrix_injective.comp hi, hv.add, fun r => ?_, hv.poly, fun z r => ?_⟩
    · rw [← hr]
      exact ⟨u r, rfl⟩
    · rw [MonoidHom.comp_apply, Function.comp_apply, Function.comp_apply,
        ← map_inv τ.rationalMatrix, ← map_mul, ← map_mul, hconj]

end Langlands.Stabilization.Elliptic.QuasiSplitRealization
