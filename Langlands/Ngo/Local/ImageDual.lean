import Langlands.GroupScheme.Torus.DiagonalizablePower
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # The diagonalizable group dual to an image -/

universe u v

namespace Langlands.Ngo.Local

open CategoryTheory _root_.AlgebraicGeometry Multiplicative
open Langlands.GroupScheme.Diagonalizable

/-- Factorization of a dual map through the dual of its image on character groups.
On all test rings the closed subgroup is the annihilator of the kernel. On
algebraically closed fields this annihilator is the pointwise image as well. -/
def ImageDualStatement : Prop :=
  ∀ {M N : Type u} [AddCommGroup M] [AddCommGroup N] (f : M →+ N),
    (∀ (A : CommRingCat.{u}) [Nontrivial A],
      let p := restrictMap A f.range.subtype
      let j := restrictMap A f.rangeRestrict
      p ≫ j = restrictMap A f ∧ Flat p.hom.hom.left ∧ Surjective p.hom.hom.left ∧
        IsClosedImmersion j.hom.hom.left) ∧
    (∀ (R : Type v) [CommRing R] (κ : Multiplicative M →* Rˣ),
      (∀ m ∈ f.ker, κ (ofAdd m) = 1) ↔
        ∃! χ : Multiplicative f.range →* Rˣ, χ.comp f.rangeRestrict.toMultiplicative = κ) ∧
    (∀ (K : Type v) [Field K] [IsAlgClosed K] (κ : Multiplicative M →* Kˣ),
      (∀ m ∈ f.ker, κ (ofAdd m) = 1) ↔
        ∃ χ : Multiplicative N →* Kˣ, χ.comp f.toMultiplicative = κ)

end Langlands.Ngo.Local
