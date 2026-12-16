import Langlands.Topology.FrontierStratification
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Finite radicial morphisms on strata

The scheme-theoretic refinement used in Ngô (5.3.3).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Topology (FrontierStratification)

universe u

namespace Langlands.AlgebraicGeometry

/-- Postcomposition with `f` bijects points valued in every algebraically closed field. -/
def BijectiveOnGeometricPoints {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K],
    Function.Bijective (fun x : Spec (CommRingCat.of K) ⟶ X => x ≫ f)

/-- A finite frontier stratification of the target, with integral locally closed
subschemes and the actual inverse images of these subschemes under `f`. -/
structure RadicialStratification {X Y : Scheme.{u}} (f : X ⟶ Y) where
  strata : FrontierStratification Y
  piece : strata.Index → Scheme.{u}
  inclusion : ∀ i, piece i ⟶ Y
  integral : ∀ i, IsIntegral (piece i)
  immersion : ∀ i, IsImmersion (inclusion i)
  range_eq : ∀ i, Set.range (inclusion i) = {y | strata.label y = i}
  finite : ∀ i, IsFinite (pullback.snd f (inclusion i))
  surjective : ∀ i, Surjective (pullback.snd f (inclusion i))
  radicial : ∀ i, UniversallyInjective (pullback.snd f (inclusion i))

/-- A finite type morphism to a Noetherian scheme which bijects geometric
points is surjective, radicial and quasi-finite. It becomes finite on strata. -/
def RadicialStratificationStatement : Prop :=
  ∀ (X Y : Scheme.{u}) (f : X ⟶ Y) [AlgebraicGeometry.IsNoetherian Y]
    [LocallyOfFiniteType f] [QuasiCompact f], BijectiveOnGeometricPoints f →
    Surjective f ∧ UniversallyInjective f ∧ LocallyQuasiFinite f ∧
      Nonempty (RadicialStratification f)

end Langlands.AlgebraicGeometry
