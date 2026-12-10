import Langlands.GroupScheme.Rational.CharacterLine
import Langlands.GroupScheme.Rational.LeviAmbientTransport
import Langlands.GroupScheme.Torus.Split

/-! # Comparison of projections to split torus Levis -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

set_option autoImplicit false

namespace Langlands.GroupScheme

variable {F : Type u} [Field F]
  {M M₁ P P₁ U : GroupScheme (Spec (CommRingCat.of F))}

/-- Two maps from a unipotent group to a split torus agree coordinate by coordinate. -/
theorem IsUnipotent.hom_eq_to_splitTorus (hU : IsUnipotent U) (hM : IsSplitTorus M)
    (f g : U ⟶ M) : f = g := by
  obtain ⟨I, hI, ⟨e⟩⟩ := hM
  let := hI
  apply (cancel_mono e.hom).mp
  apply Pi.hom_ext
  intro i
  let a : rationalCharacters U := (f ≫ e.hom) ≫ Pi.π (fun _ : I => (Gm _).toGrp) i
  let b : rationalCharacters U := (g ≫ e.hom) ≫ Pi.π (fun _ : I => (Gm _).toGrp) i
  exact (hU.rationalCharacter_eq_zero a).trans (hU.rationalCharacter_eq_zero b).symm

/-- For a Levi-first multiplication isomorphism with unipotent radical, a homomorphism
to a split torus is determined by its Levi restriction. -/
theorem hom_eq_to_splitTorus_of_levi (l : M₁ ⟶ P₁) (iU : U ⟶ P₁)
    (hU : IsUnipotent U) (hmul : IsIso (subgroupMultiplication l iU))
    (hM : IsSplitTorus M) {f g : P₁ ⟶ M} (hl : l ≫ f = l ≫ g) : f = g := by
  let := hmul
  apply Grp.hom_ext
  apply (cancel_epi (subgroupMultiplication l iU)).mp
  rw [← subgroupMultiplication_postcomp l iU f, ← subgroupMultiplication_postcomp l iU g, hl,
    hU.hom_eq_to_splitTorus hM (iU ≫ f) (iU ≫ g)]

/-- Compatible inclusions of split torus Levis give compatible projections for any
homomorphic retractions of the Levi inclusions. -/
def SplitTorusLeviProjectionComparisonStatement : Prop :=
  ∀ (l : M ⟶ P) (l₁ : M₁ ⟶ P₁) (iU : U ⟶ P₁) (π : P ⟶ M) (π₁ : P₁ ⟶ M₁)
    (f : P₁ ⟶ P) (k : M₁ ⟶ M),
    IsUnipotent U → IsIso (subgroupMultiplication l₁ iU) → IsSplitTorus M →
    l ≫ π = 𝟙 M → l₁ ≫ π₁ = 𝟙 M₁ → l₁ ≫ f = k ≫ l →
    π₁ ≫ k = f ≫ π

theorem splitTorusLeviProjectionComparison :
    SplitTorusLeviProjectionComparisonStatement (M := M) (M₁ := M₁)
      (P := P) (P₁ := P₁) (U := U) := by
  intro l l₁ iU π π₁ f k hU hmul hM hπ hπ₁ hl
  apply hom_eq_to_splitTorus_of_levi l₁ iU hU hmul hM
  rw [← Category.assoc, hπ₁, Category.id_comp, ← Category.assoc, hl, Category.assoc, hπ,
    Category.comp_id]

end Langlands.GroupScheme
