import Langlands.Stabilization.Singular.SemisimpleOrbit
import Langlands.Stabilization.Elliptic.AdelicRegrouping

/-! # Global compact finiteness and integrability of semisimple orbital terms -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.BaseChange Langlands.Global Langlands.GroupScheme Langlands.TraceFormula
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Singular
open Elliptic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- The geometric classes that admit the indicated connected reductive
centralizer data, counted once regardless of presentation. -/
abbrev SemisimpleClasses (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) :=
  {z : GeometricClass F G // ∃ r : SemisimpleDatum F G, r.geometricClass = z}

/-- Geometric classes together with an adelic conjugacy class above them. -/
abbrev SemisimpleOrbits (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) :=
  Σ z : SemisimpleClasses F G, AdelicClasses F G z.val

/-- Compact finiteness across the geometric classes, properness, integrability
and finite support of ordinary orbital values in each geometric class. -/
def SemisimpleFinitenessStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    (∀ C : Set (AdelicGroupPoints F G), IsCompact C →
      {z : SemisimpleClasses F G | ∃ x ∈ C, x ∈ adelicLocus F G z.val}.Finite ∧
      {a : SemisimpleOrbits F G | ∃ x ∈ C, ConjClasses.mk x = a.2.val}.Finite) ∧
    ∀ (r : SemisimpleDatum F G),
      (∀ y : adelicLocus F G r.geometricClass,
        Topology.IsClosedEmbedding (twistedOrbitFunction (MonoidHom.id _) y.val id)) ∧
      ∀ (dg : Measure (AdelicGroupPoints F G)) [dg.IsHaarMeasure]
        (m : RegularOrbitalMeasures (MonoidHom.id _) dg (adelicLocus F G r.geometricClass))
        (f : AdelicGroupPoints F G → ℂ), Continuous f → HasCompactSupport f →
        (∀ y : adelicLocus F G r.geometricClass,
          Integrable (twistedOrbitFunction (MonoidHom.id _) y.val f) (m.quotient y)) ∧
        ∀ s : AdelicRepresentatives F G r.geometricClass,
          (Function.support (orbitalValue m f ∘ adelicPoint F G r.geometricClass s)).Finite

end Langlands.Stabilization.Singular
