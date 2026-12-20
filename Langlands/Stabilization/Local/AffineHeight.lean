import Langlands.Endoscopy.LocalHeight
import Langlands.Endoscopy.TwistedSpace

/-! # The affine lattice of a twisted Levi over a nonarchimedean field -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local

open Endoscopy GroupScheme

universe u v

variable {F : Type u} [Field F] {M : GroupScheme (Spec (CommRingCat.of F))}
  (τ : M ≅ M)

/-- Rational characters of the Levi fixed by the twist. -/
def invariantCharacters : AddSubgroup (rationalCharacters M) :=
  (characterRestrict τ.hom - AddMonoidHom.id _).ker

/-- The real height space in invariant character coordinates. -/
abbrev HeightSpace := invariantCharacters τ →+ ℝ

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Restrict the local logarithm to the invariant characters. -/
def leviHeight : Additive (rationalPoints M) →+ HeightSpace τ where
  toFun m := (localHeight M m.toMul).toAdd.comp (invariantCharacters τ).subtype
  map_zero' := by ext; simp
  map_add' m n := by ext; simp

/-- The period lattice for translations of the affine height space. -/
abbrev heightLattice : AddSubgroup (HeightSpace τ) := (leviHeight τ).range

/-- The subgroup `M(F)¹` for the twisted height. -/
def heightKernel : Subgroup (rationalPoints M) := (leviHeight τ).ker.toSubgroup

variable {X : Type v} (B : TwistedSpace (rationalPoints M) X)

/-- Left orbits under the kernel of the twisted height. -/
def heightOrbits : Setoid X where
  r x y := ∃ g ∈ heightKernel τ, B.left g x = y
  iseqv := by
    constructor
    · exact fun x => ⟨1, (heightKernel τ).one_mem, B.one_left x⟩
    · rintro x y ⟨g, hg, rfl⟩
      exact ⟨g⁻¹, (heightKernel τ).inv_mem hg, by rw [← B.mul_left, inv_mul_cancel, B.one_left]⟩
    · rintro x y z ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
      exact ⟨h * g, (heightKernel τ).mul_mem hh hg, B.mul_left _ _ _⟩

/-- Coordinate of the natural affine height, taking `δ` to zero. -/
def affineHeight (δ x : X) : heightLattice τ :=
  (leviHeight τ).rangeRestrict (Additive.ofMul ((B.chart δ).symm x))

/-- The normalization, translation laws, independence of the origin up to
translation, and identification of the affine lattice with the orbit quotient. -/
def AffineHeightStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {M : GroupScheme (Spec (CommRingCat.of F))} (τ : M ≅ M)
    {X : Type v} (B : TwistedSpace (rationalPoints M) X) (δ : X),
    (∀ m, B.ad δ m = rationalPoints.map τ.hom m) →
    (∀ (m : rationalPoints M) (χ : invariantCharacters τ),
      Real.exp (leviHeight τ (Additive.ofMul m) χ) =
        LocalField.residueNormalizedAbsoluteValue F (rationalCharacterEval χ.val m : F)) ∧
    (∀ m x, affineHeight τ B δ (B.left m x) =
      (leviHeight τ).rangeRestrict (Additive.ofMul m) + affineHeight τ B δ x) ∧
    (∀ m x, affineHeight τ B δ (B.right x m) =
      affineHeight τ B δ x + (leviHeight τ).rangeRestrict (Additive.ofMul m)) ∧
    (∀ m x, affineHeight τ B δ (B.conj m x) = affineHeight τ B δ x) ∧
    (∀ δ' x, affineHeight τ B δ' x = affineHeight τ B δ x - affineHeight τ B δ δ') ∧
    (∃ e : Quotient (heightOrbits τ B) ≃ ↥(heightLattice τ),
      ∀ x, e (Quotient.mk _ x) = affineHeight τ B δ x)

end Langlands.Stabilization.Local
