import Langlands.Stabilization.Geometric.OrbitalClasses
import Langlands.GroupScheme.JordanComponents.SpectralPoint
import Langlands.GroupScheme.JordanComponents.ClosedLift
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

/-! # Polynomial powers of unipotent points in closed subgroups -/

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial
open Langlands.GroupScheme Langlands.GroupScheme.JordanComponents
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [CharZero F] {C D : Component F}

/-- A single polynomial point interpolating every nonnegative power. -/
def PolynomialPowers (C : Component F) (x : C.points) : Prop :=
  ∃ y : C.G.affinePoints (CommAlgCat.of F F[X]), ∀ k : ℕ, specialize (aeval (k : F)) y = x ^ k

namespace PolynomialPowers

private theorem nilpotent {n : ℕ} (M : Matrix (Fin n) (Fin n) F)
    (P : Matrix (Fin n) (Fin n) F[X]) (hP : ∀ k : ℕ, (aeval (k : F)).mapMatrix P = M ^ k) :
    IsNilpotent (M - 1) := by
  let d := (Finset.univ.sup fun a : Fin n × Fin n => (P a.1 a.2).natDegree) + 1
  refine ⟨d, ?_⟩
  ext i j
  have hd : (P i j).natDegree < d := Nat.lt_succ_of_le
    (Finset.le_sup (f := fun a : Fin n × Fin n => (P a.1 a.2).natDegree) (Finset.mem_univ (i,j)))
  have step (m k : ℕ) : (fwdDiff (1 : F))^[m] (P i j).eval (k : F) =
      ((M - 1) ^ m * M ^ k) i j := by
    induction m generalizing k with
    | zero =>
      simpa [AlgHom.mapMatrix_apply, coe_aeval_eq_eval] using congrArg (fun A => A i j) (hP k)
    | succ m ih =>
      rw [Function.iterate_succ_apply', fwdDiff, ← Nat.cast_succ, ih, ih,
        pow_succ (M - 1), mul_assoc, sub_mul, one_mul, pow_succ', mul_sub, Matrix.sub_apply]
  simpa [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hd] using (step d 0).symm

theorem unipotent {x : C.points} (h : PolynomialPowers C x) : C.Unipotent x := by
  obtain ⟨y, hy⟩ := h
  intro n ρ
  refine nilpotent _ (ρ.affineMatrix (CommAlgCat.of F F[X]) y) fun k => ?_
  rw [← rationalMatrix_specialize, hy, map_pow, Units.val_pow_eq_pow_val]

/-- If a positive power lifts through a closed immersion, interpolate its powers
in the subgroup and specialize at the reciprocal of the exponent. -/
theorem interpolate (f : D.G ⟶ C.G) (hf : IsClosedSubgroup f) {x : C.points}
    (hx : C.Unipotent x) (e : ℕ) (he : 0 < e) {p : D.points}
    (hp : rationalPoints.map f p = x ^ e) :
    ∃ y : D.G.affinePoints (CommAlgCat.of F F[X]),
      (∀ k : ℕ, specialize (aeval (k : F)) y = p ^ k) ∧
      rationalPoints.map f (specialize (aeval ((e : F)⁻¹)) y) = x := by
  let := C.reductive.isAffineHom
  let := C.reductive.smooth
  let := D.reductive.isAffineHom
  have : IsAffine D.G.X.left := isAffine_of_isAffineHom D.G.X.hom
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement F C.G inferInstance inferInstance
  have : Mono ρ.hom.hom := hρ.mono_overHom
  have hσ := isClosedSubgroup_restrict ρ hρ f hf
  have : Mono (ρ.restrict f).hom.hom := hσ.mono_overHom
  obtain ⟨P, hP, hk, h₁⟩ := exists_polynomial_unipotent_family _ (hx n ρ) e he
  have hpow (k : ℕ) : ((ρ.restrict f).rationalMatrix (p ^ k) : Matrix (Fin n) (Fin n) F) =
      (aeval (k : F)).mapMatrix P := by
    rw [rationalMatrix_restrict, ← rationalPoints.map_apply, map_pow, hp, ← pow_mul,
      map_pow, Units.val_pow_eq_pow_val, hk]
  obtain ⟨y, hy⟩ := exists_affinePoint_of_specializations _ hσ F[X]
    (fun k : ℕ => (aeval (k : F) : F[X] →ₐ[F] F))
    (fun b hb => UnipotentMatrix.polynomial_eq_zero_of_eval_natCast F b fun k => by
      simpa using hb k) hP.unit fun k => ⟨p ^ k, by rw [IsUnit.unit_spec]; exact hpow k⟩
  refine ⟨y, fun k => ?_, ?_⟩
  · apply (ρ.restrict f).rationalMatrix_injective
    apply Units.ext
    rw [rationalMatrix_specialize, hy, IsUnit.unit_spec, hpow]
  · apply ρ.rationalMatrix_injective
    apply Units.ext
    rw [rationalPoints.map_apply, ← rationalMatrix_restrict, rationalMatrix_specialize, hy,
      IsUnit.unit_spec, h₁]

theorem of_map (f : D.G ⟶ C.G) (hf : IsClosedSubgroup f) {p : D.points}
    (hx : C.Unipotent (rationalPoints.map f p)) : PolynomialPowers D p := by
  obtain ⟨y, hy, _⟩ := interpolate f hf hx 1 Nat.one_pos (p := p) (pow_one _).symm
  exact ⟨y, hy⟩

end PolynomialPowers

end Langlands.Stabilization.Geometric.Descent
