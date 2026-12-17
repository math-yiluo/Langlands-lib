import Langlands.CategoryTheory.GroupoidCardinality
import WeilConjectures.Mathlib.CategoryTheory.Endofunctor.Algebra

/-! # Invariance of fixed groupoid mass under a full functor with finite kernel -/

open CategoryTheory CategoryTheory.Endofunctor

namespace Langlands.GroupoidCardinality

universe u v u' v' w

/-- The automorphisms of `x` inducing the identity under `π`. -/
abbrev InertiaKernel {C : Type u} [Category.{v} C] [IsGroupoid C]
    {D : Type u'} [Category.{v'} D] (π : C ⥤ D) (x : C) :=
  {f : x ⟶ x // π.map f = 𝟙 (π.obj x)}

/-- Under a full and essentially surjective equivariant functor with finite
kernel, the groupoid of fixed objects has the same mass for pulled back weights.
The structure isomorphism of a fixed object points from its translate to it. -/
def FixedGroupoidMassStatement : Prop :=
  ∀ (C : Type u) [Category.{v} C] [IsGroupoid C]
    (D : Type u') [Category.{v'} D] [IsGroupoid D]
    (π : C ⥤ D) [π.Full] [π.EssSurj],
    (∀ x, Finite (InertiaKernel π x)) →
    ∀ (F : C ⥤ C) (G : D ⥤ D) (e : π ⋙ G ≅ F ⋙ π) (h : IsFinite (IsoAlgebra G)),
      ∃ h' : IsFinite (IsoAlgebra F), ∀ (K : Type w) [Field K] [CharZero K]
        (a : Weight (IsoAlgebra G) K),
        weightedCard h' (a.pullback (IsoAlgebra.mapOfNatIso e)) = weightedCard h a

end Langlands.GroupoidCardinality
