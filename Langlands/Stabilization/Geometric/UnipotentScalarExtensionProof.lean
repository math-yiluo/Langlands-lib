import Langlands.Stabilization.Geometric.UnipotentScalarExtension
import Langlands.GroupScheme.JordanComponentsProof
import Langlands.GroupScheme.Rational.ValuedRepresentationBaseChange
import Langlands.GroupScheme.Torus.RationalCharacterSeparation

/-! # Unipotence in one closed embedding and over a field extension -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.JordanComponents
open Langlands.AlgebraicGeometry.PointTopology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] {n : ℕ}

/-- On a polynomial family of powers, a forward difference at the integers
multiplies by the matrix minus the identity. -/
private theorem nilpotent_of_polynomial_powers {M : Matrix (Fin n) (Fin n) F}
    (P : Matrix (Fin n) (Fin n) F[X]) (hP : ∀ k : ℕ, (aeval (k : F)).mapMatrix P = M ^ k) :
    IsNilpotent (M - 1) := by
  let N := (Finset.univ.sup fun a : Fin n × Fin n => (P a.1 a.2).natDegree) + 1
  refine ⟨N, ?_⟩
  ext i j
  have he (d k : ℕ) : ((fwdDiff 1)^[d] (fun t => eval t (P i j))) (k : F) =
      ((M - 1) ^ d * M ^ k) i j := by
    induction d generalizing k with
    | zero => simp [← hP k, AlgHom.mapMatrix_apply, Matrix.map_apply, coe_aeval_eq_eval]
    | succ d ih =>
      rw [Function.iterate_succ_apply', fwdDiff, ← Nat.cast_succ, ih, ih,
        ← Matrix.sub_apply, ← mul_sub, pow_succ (M - 1), mul_assoc, sub_mul,
        one_mul, pow_succ']
  have hd : (P i j).natDegree < N :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun a : Fin n × Fin n =>
      (P a.1 a.2).natDegree) (Finset.mem_univ (i,j)))
  simpa only [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hd, Pi.zero_apply,
    pow_zero, mul_one, Matrix.zero_apply] using (he N 0).symm

variable [CharZero F] {C : Component F} {x : C.points}

/-- Lift the polynomial powers through the closed immersion, then take
matrix entries in an arbitrary representation. -/
theorem Component.unipotent_of_closed_embedding (ρ : MatrixRepresentation C.G (Fin n))
    (hρ : IsClosedSubgroup ρ)
    (h : IsNilpotent ((ρ.rationalMatrix x : Matrix (Fin n) (Fin n) F) - 1)) :
    C.Unipotent x := by
  let := C.reductive.isAffineHom
  let := isAffine_of_isAffineHom C.G.X.hom
  have : Mono ρ.hom.hom := hρ.mono_overHom
  obtain ⟨P, hp, hev, _⟩ := exists_polynomial_unipotent_family _ h 1 one_pos
  simp only [one_mul] at hev
  obtain ⟨y, hy⟩ := exists_affinePoint_of_specializations ρ hρ F[X]
    (fun k : ℕ => (aeval (k : F) : F[X] →ₐ[F] F))
    (fun b hb => UnipotentMatrix.polynomial_eq_zero_of_eval_natCast F b fun k => by
      simpa using hb k) hp.unit fun k => ⟨x ^ k, by
        rw [IsUnit.unit_spec, hev, map_pow, Units.val_pow_eq_pow_val]⟩
  have hspec (k : ℕ) : specialize (aeval (k : F)) y = x ^ k := by
    apply ρ.rationalMatrix_injective
    apply Units.ext
    rw [rationalMatrix_specialize, hy, IsUnit.unit_spec, hev, map_pow, Units.val_pow_eq_pow_val]
  intro m τ
  apply nilpotent_of_polynomial_powers (τ.affineMatrix (CommAlgCat.of F F[X]) y).val
  intro k
  rw [← rationalMatrix_specialize, hspec, map_pow, Units.val_pow_eq_pow_val]

variable {K : Type u} [Field K] [CharZero K] [Algebra F K] {D : Component K}

theorem ComponentLocalization.unipotent_iff (l : ComponentLocalization C D) (x : C.points) :
    D.Unipotent (l.onPoints x) ↔ C.Unipotent x := by
  let := C.reductive.smooth
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement F C.G C.reductive.isAffineHom inferInstance
  let b := algebraBaseMap F K
  let τ := (ρ.baseChange b).restrict l.iso.inv
  have hτ : IsClosedSubgroup τ :=
    ((hρ.baseChange b).comp_iso (GeneralLinear.baseChangeIso (Fin n) b)).iso_comp l.iso.symm
  have eq : τ.rationalMatrix (l.onPoints x) =
      Matrix.GeneralLinearGroup.map (algebraMap F K) (ρ.rationalMatrix x) := by
    rw [ComponentLocalization.onPoints, MonoidHom.comp_apply, rationalPoints.map_apply,
      MatrixRepresentation.rationalMatrix_restrict, Category.assoc, ← Grp.comp_hom_hom,
      Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id,
      RationalCharacterSeparation.rationalExtend_eq_geometricRationalPointHom,
      geometricRationalPointHom_apply]
    exact ρ.rationalMatrix_baseChange_geometricRationalPoint x
  have he : (τ.rationalMatrix (l.onPoints x)).val - 1 =
      (algebraMap F K).mapMatrix ((ρ.rationalMatrix x).val - 1) := by
    rw [eq, map_sub, map_one]
    rfl
  constructor
  · intro hx
    apply C.unipotent_of_closed_embedding ρ hρ
    obtain ⟨d, hd⟩ := hx n τ
    rw [he, ← map_pow, ← map_zero (algebraMap F K).mapMatrix] at hd
    exact ⟨d, Matrix.map_injective (algebraMap F K).injective hd⟩
  · intro hx
    apply D.unipotent_of_closed_embedding τ hτ
    rw [he]
    exact (hx n ρ).map _

theorem unipotentScalarExtension : UnipotentScalarExtensionStatement.{u} := by
  intro F _ _ C x
  refine ⟨fun n ρ hρ => ⟨fun h => h n ρ, C.unipotent_of_closed_embedding ρ hρ⟩, ?_⟩
  intro K _ _ _ D l
  exact l.unipotent_iff x

end Langlands.Stabilization.Geometric
