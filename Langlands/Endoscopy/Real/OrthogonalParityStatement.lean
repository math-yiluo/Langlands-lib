import Langlands.Endoscopy.Real.OrthogonalSectionStatement
import Langlands.Endoscopy.Parameter.ConjugateDuality
import Langlands.Endoscopy.Parameter.LocalGL
import Langlands.LinearAlgebra.ComplexPolynomialRootsProof
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # The even orthogonal image in general linear parameter classes -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Parameter Polynomial

universe u v

/-- Two nondegenerate symmetric complex forms invariant under the same family
of automorphisms differ by a change of variables commuting with that family. -/
theorem invariant_symmetric_congruence {V : Type v} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {Γ : Type u} (ρ : Γ → (V ≃ₗ[ℂ] V))
    (B D : LinearMap.BilinForm ℂ V) (hb : B.Nondegenerate) (hd : D.Nondegenerate)
    (sb : ∀ x y, B x y = B y x) (sd : ∀ x y, D x y = D y x)
    (ib : ∀ γ x y, B (ρ γ x) (ρ γ y) = B x y)
    (id' : ∀ γ x y, D (ρ γ x) (ρ γ y) = D x y) :
    ∃ T : V ≃ₗ[ℂ] V, (∀ γ x, T (ρ γ x) = ρ γ (T x)) ∧ ∀ x y, B (T x) (T y) = D x y := by
  let e := (D.toDual hd).trans (B.toDual hb).symm
  let A : Module.End ℂ V := e.toLinearMap
  have he (x y) : B (A x) y = D x y :=
    LinearMap.BilinForm.apply_toDual_symm_apply (hB := hb) (D.toDual hd x) y
  have ha (x y) : B (A x) y = B x (A y) := by rw [he, sd, sb x, he]
  have hc (γ x) : A (ρ γ x) = ρ γ (A x) := by
    apply (B.toDual hb).injective
    ext y
    obtain ⟨z, rfl⟩ := (ρ γ).surjective y
    change B (A (ρ γ x)) (ρ γ z) = B (ρ γ (A x)) (ρ γ z)
    rw [he, id', ib, he]
  have powers (n : ℕ) : (∀ γ x, (A^n) (ρ γ x) = ρ γ ((A^n) x)) ∧
      ∀ x y, B ((A^n) x) y = B x ((A^n) y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      constructor
      · intro γ x
        rw [pow_succ, Module.End.mul_apply, hc, ih.1, Module.End.mul_apply]
      · intro x y
        calc
          B ((A^(n+1)) x) y = B (A ((A^n) x)) y := by rw [pow_succ']; rfl
          _ = B x ((A^n) (A y)) := (ha _ _).trans (ih.2 _ _)
          _ = B x ((A^(n+1)) y) := by rw [pow_succ]; rfl
  have polys (p : ℂ[X]) : (∀ γ x, (aeval A p) (ρ γ x) = ρ γ ((aeval A p) x)) ∧
      ∀ x y, B ((aeval A p) x) y = B x ((aeval A p) y) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      constructor
      · intro γ x
        simp only [map_add, LinearMap.add_apply, hp.1, hq.1]
      · intro x y
        simp only [map_add, LinearMap.add_apply, hp.2, hq.2]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul]
      constructor
      · intro γ x
        simp only [LinearMap.smul_apply, map_smul, (powers n).1]
      · intro x y
        simp only [LinearMap.smul_apply, map_smul, (powers n).2]
  obtain ⟨p, hp⟩ := complexPolynomialRoots V A ((Module.End.isUnit_iff _).mpr e.bijective) 2
    (by decide)
  have hinj : Function.Injective (aeval A p) := by
    intro x y h
    apply e.injective
    change A x = A y
    rw [← hp, sq, Module.End.mul_apply, Module.End.mul_apply, h]
  refine ⟨LinearEquiv.ofBijective (aeval A p) ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩,
    (polys p).1, ?_⟩
  intro x y
  change B ((aeval A p) x) ((aeval A p) y) = D x y
  rw [← (polys p).2, ← Module.End.mul_apply, ← sq, hp, he]

/-- Complex realization of a sign character. -/
def complexSign {Γ : Type u} [Group Γ] (χ : Γ →* ℤˣ) : Γ →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp χ

/-- A numbering of the standard basis for use with `Parameter.ComplexGL`. -/
def orthogonalBasis (m : ℕ) : Module.Basis (Fin (2 * (m + 1))) ℂ (Space m ℂ) :=
  (Pi.basisFun ℂ (Index m)).reindex (Fintype.equivOfCardEq (by
    simp only [Index, Half, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    omega))

/-- The general linear representation in these coordinates. -/
def orthogonalGL (m : ℕ) : full m (1 : ℂˣ) →* ComplexGL (2 * (m + 1)) :=
  ((Matrix.GeneralLinearGroup.toLin' (orthogonalBasis m)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (Space m ℂ))).symm.toMonoidHom.comp
      (full m (1 : ℂˣ)).subtype

/-- The standard image of a section in the parameter coordinates. -/
def OrthogonalSection.toGL {m : ℕ} {Γ : Type u} [Group Γ] {χ : Γ →* ℤˣ}
    (φ : OrthogonalSection m χ) : Γ →* ComplexGL (2 * (m + 1)) :=
  (orthogonalGL m).comp φ.toFull

/-- Parity and determinant describe the image, and linear equivalence of
standard images is the union of the two possible transporter conditions. -/
def OrthogonalParityStatement : Prop :=
  ∀ (m : ℕ) {Γ : Type u} [Group Γ] (χ : Γ →* ℤˣ),
    (∀ ρ : Γ →* ComplexGL (2 * (m + 1)),
      ForEvenO (m + 1) (complexSign χ) ρ ↔
        ∃ (φ : OrthogonalSection m χ) (g : ComplexGL (2 * (m + 1))),
          ∀ γ, g * φ.toGL γ = ρ γ * g) ∧
    ∀ φ ψ : OrthogonalSection m χ,
      (∃ g : ComplexGL (2 * (m + 1)), ∀ γ, g * φ.toGL γ = ψ.toGL γ * g) ↔
        ∃ (h : dual m) (a : ℤˣ), φ.Intertwines ψ h a

end Langlands.Endoscopy.Real
