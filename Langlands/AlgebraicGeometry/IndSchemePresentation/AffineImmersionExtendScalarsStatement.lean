import Langlands.AlgebraicGeometry.IndSchemePresentation.AffineImmersion
import Langlands.Algebra.Category.CommAlgCatExtendScalars
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Finiteness.Defs

/-! # Closed immersions and immersions on affine tests under extension of scalars -/

universe u v

open CategoryTheory

namespace Langlands

/-- Let `K` be a commutative `k`-algebra that is free and finite as a `k`-module. Restricting a
natural transformation `α : F' ⟶ F` of functors on commutative `K`-algebras along the extension
of scalars `A ↦ K ⊗[k] A` keeps it a closed immersion on affine tests, respectively an immersion
on affine tests. Geometrically: the Weil restriction along the finite free map
`Spec K → Spec k` of a closed, respectively locally closed, subfunctor is closed, respectively
locally closed. -/
def AffineImmersionExtendScalarsStatement : Prop :=
  ∀ (k K : Type u) [CommRing k] [CommRing K] [Algebra k K] [Module.Free k K]
    [Module.Finite k K] {F F' : CommAlgCat.{u} (CommRingCat.of K) ⥤ Type v} (α : F' ⟶ F),
    (IsClosedImmersionOnAffines α → IsClosedImmersionOnAffines
      (Functor.whiskerLeft (CommAlgCat.extendScalars (CommRingCat.of k) K) α)) ∧
    (IsImmersionOnAffines α → IsImmersionOnAffines
      (Functor.whiskerLeft (CommAlgCat.extendScalars (CommRingCat.of k) K) α))

end Langlands
