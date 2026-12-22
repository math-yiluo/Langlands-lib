import Langlands.ClassFieldTheory.Global.AbsoluteWeilGroup

/-! # Descent from the global Weil group to a finite Galois layer -/

namespace Langlands.Stabilization.Ordinary.Local

open Langlands.ClassFieldTheory.Global

universe u

attribute [local instance] FiniteGaloisLayer.galoisTopology

/-- If a transitive system of Weil maps has surjective limit projections, each such
projection is open and its kernel is the closed commutator subgroup of the preimage
of the idèle class group at that layer. -/
def WeilLevelAbelianizationStatement : Prop :=
  ∀ (c : FundamentalClass.ClassFamily.{u}) (F : Type u) [Field F] [NumberField F]
    (Ω : Type u) [Field Ω] [Algebra F Ω] (h : FundamentalClass.Restriction c)
    (S : WeilMapSystem c F Ω h), (∀ L, Function.Surjective (S.toLevel L)) →
    ∀ K : FiniteGaloisIntermediateField F Ω,
      let U := ((RelativeWeilGroup.projection c F K).comp (S.toLevel K).toMonoidHom).ker
      IsOpenMap (S.toLevel K) ∧ (S.toLevel K).toMonoidHom.ker = (⁅U, U⁆).topologicalClosure

end Langlands.Stabilization.Ordinary.Local
