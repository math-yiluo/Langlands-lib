import Langlands.Ngo.Local.FixedTorusComponents
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Geometric components of diagonalizable groups -/

noncomputable section

namespace Langlands.Ngo.Local

open Multiplicative

universe u

/-- The group of characters of the torsion subgroup of the character lattice. -/
abbrev DiagonalComponents (K M : Type u) [Field K] [AddCommGroup M] :=
  Multiplicative (Submodule.torsion ℤ M) →* Kˣ

variable (K : Type u) [Field K] (M : Type u) [AddCommGroup M]

/-- Restriction of a point to torsion characters. -/
def diagonalComponentProjection : (Multiplicative M →* Kˣ) →* DiagonalComponents K M where
  toFun χ := χ.comp (Submodule.torsion ℤ M).subtype.toAddMonoidHom.toMultiplicative
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Pull back on torsion characters along the map of character groups. -/
def diagonalComponentMap {M N : Type u} [AddCommGroup M] [AddCommGroup N] (f : N →+ M) :
    DiagonalComponents K M →* DiagonalComponents K N where
  toFun χ := χ.comp ((f.comp (Submodule.torsion ℤ N).subtype.toAddMonoidHom).codRestrict
    (Submodule.torsion ℤ M).toAddSubgroup (by
      intro x
      obtain ⟨a, ha⟩ := x.property
      refine ⟨a, ?_⟩
      change a.val • f x.val = 0
      rw [← map_zsmul, show a.val • x.val = 0 from ha, map_zero])).toMultiplicative
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The canonical identification of geometric components with characters of torsion
is natural for every map of finitely generated character groups. -/
def DiagonalComponentsStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (M : Type u) [AddCommGroup M] [Module.Finite ℤ M],
    Function.Surjective (diagonalComponentProjection K M) ∧
    ∃! e : ConnectedComponents (PrimeSpectrum (AddMonoidAlgebra K M)) ≃ DiagonalComponents K M,
      (∀ χ, e (diagonalPoint χ) = diagonalComponentProjection K M χ) ∧
      ∀ {N : Type u} [AddCommGroup N] [Module.Finite ℤ N] (f : N →+ M)
        (e' : ConnectedComponents (PrimeSpectrum (AddMonoidAlgebra K N)) ≃ DiagonalComponents K N),
        (∀ χ, e' (diagonalPoint χ) = diagonalComponentProjection K N χ) →
        ∀ p, e' (PrimeSpectrum.comap (AddMonoidAlgebra.mapDomainRingHom K f) p) =
          diagonalComponentMap K f (e p)

end Langlands.Ngo.Local
