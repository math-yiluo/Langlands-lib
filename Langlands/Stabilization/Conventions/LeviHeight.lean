import Langlands.Global.AdelicCharacterLog
import Langlands.Global.AdelicLocalModularComparison

/-! # Global and finite-set Levi heights in character coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Conventions

open Global Global.AdelicGroupPoints GroupScheme

universe u

variable {k : Type u} [Field k] [NumberField k]
  {M : GroupScheme (Spec (CommRingCat.of k))}

/-- Pair the local height with a global rational character. This evaluates
its projection to the global space. -/
def projectedLocalLog (χ : rationalCharacters M) (x : AdelicGroupPoints k M) (i : Place k) : ℝ :=
  Real.log ((localCharacterNorm k M χ.toMul i (atPlace k M i x) : ℝ≥0) : ℝ)

/-- Restrict to characters fixed by the twisting action. -/
abbrev invariantCharacter (δ : M ≅ M) :=
  {χ : rationalCharacters M // characterRestrict δ.hom χ = χ}

/-- The MW group height in global invariant character coordinates. -/
def mwLeviLog (δ : M ≅ M) (x : AdelicGroupPoints k M) (χ : invariantCharacter δ) : ℝ :=
  (∑ w : NumberField.InfinitePlace k, projectedLocalLog χ.val x (.inl w)) +
    ∑ᶠ v : FinitePlace k, projectedLocalLog χ.val x (.inr v)

/-- In a fixed rational chart, `z` represents the chosen local origins outside
`S`. Their coordinates in the chart of the rational point give the correction
in VI.1.1 through the inverse coordinate `z⁻¹` of that point. -/
def mwFiniteLog (δ : M ≅ M) (S : Finset (FinitePlace k))
    (x z : AdelicGroupPoints k M) (χ : invariantCharacter δ) : ℝ :=
  (∑ w : NumberField.InfinitePlace k, projectedLocalLog χ.val x (.inl w)) +
    (∑ v ∈ S, projectedLocalLog χ.val x (.inr v)) -
    ∑ᶠ v ∈ (S : Set (FinitePlace k))ᶜ, projectedLocalLog χ.val z⁻¹ (.inr v)

/-- Local and global normalization, the correction outside a finite set, and
the ordinary specialization. -/
def LeviHeightStatement : Prop :=
  ∀ (k : Type u) [Field k] [NumberField k]
    (M : GroupScheme (Spec (CommRingCat.of k))) [IsAffine M.X.left]
    (δ : M ≅ M) (x : AdelicGroupPoints k M),
    (∀ χ : rationalCharacters M, Real.exp (characterLog k M x χ) =
      ((characterNorm k M χ.toMul x : ℝ≥0) : ℝ)) ∧
    (∀ χ : rationalCharacters M, ∀ i : Place k,
      projectedLocalLog χ x i = characterLog k M (ofPlace k M i (atPlace k M i x)) χ) ∧
    (∀ χ : rationalCharacters M, Function.HasFiniteSupport fun v : FinitePlace k =>
      projectedLocalLog χ x (.inr v)) ∧
    (∀ χ : invariantCharacter δ, mwLeviLog δ x χ = characterLog k M x χ.val) ∧
    (∀ χ : invariantCharacter δ, mwLeviLog δ (AdelicGroupPoints.map k M M δ.hom x) χ =
      mwLeviLog δ x χ) ∧
    (∀ χ : invariantCharacter δ, ∀ y : RationalGroupPoints k M,
      mwLeviLog δ (x * rational k M y) χ = mwLeviLog δ x χ) ∧
    (∀ (S : Finset (FinitePlace k)) (z : AdelicGroupPoints k M)
      (K : ∀ v : FinitePlace k, Subgroup (PlaceGroupPoints k M (.inr v))),
      (∀ v ∉ S, IsCompact (K v : Set (PlaceGroupPoints k M (.inr v)))) →
      (∀ v ∉ S, atPlace k M (.inr v) (x * z⁻¹) ∈ K v) →
      ∀ χ : invariantCharacter δ, mwFiniteLog δ S x z χ = characterLog k M x χ.val) ∧
    (∀ χ : rationalCharacters M, ∃ h : characterRestrict (Iso.refl M).hom χ = χ,
      mwLeviLog (Iso.refl M) x ⟨χ, h⟩ = characterLog k M x χ)

end Langlands.Stabilization.Conventions
