import Langlands.Stabilization.Singular.SemisimpleFiniteness
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported

/-! # Orbital distributions on a fixed compact support -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Function
open Langlands.Global Langlands.TraceFormula Langlands.BaseChange
open scoped CategoryTheory.MonObj BoundedContinuousFunction

namespace Langlands.Stabilization.Singular
open Elliptic

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

/-- Continuous tests vanishing off `K`, with the supremum norm. -/
def orbitalStage {X : Type} [TopologicalSpace X] (K : Set X) : Submodule ℂ (X →ᵇ ℂ) where
  carrier := {f | ∀ x, x ∉ K → f x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro f g hf hg x hx
    change f x + g x = 0
    rw [hf x hx, hg x hx, add_zero]
  smul_mem' := by
    intro c f hf x hx
    change c • f x = 0
    rw [hf x hx, smul_zero]

/-- A single finite set suffices throughout a compact support stage. Every
weighted orbital sum on that stage is a continuous linear functional. -/
def OrbitalStageStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (r : SemisimpleDatum F G) (dg : Measure (AdelicGroupPoints F G)) [dg.IsHaarMeasure]
    (m : RegularOrbitalMeasures (MonoidHom.id _) dg (adelicLocus F G r.geometricClass))
    (t : AdelicRepresentatives F G r.geometricClass)
    (K : Set (AdelicGroupPoints F G)), IsCompact K →
    let P := fun (f : orbitalStage K) b => orbitalValue m f.val (adelicPoint F G r.geometricClass t b)
    (∃ D : Finset (AdelicClasses F G r.geometricClass), ∀ f, support (P f) ⊆ D) ∧
    ∀ w : AdelicClasses F G r.geometricClass → ℂ,
      ∃ L : orbitalStage K →L[ℂ] ℂ, ∀ f, L f = ∑ᶠ b, w b * P f b

end Langlands.Stabilization.Singular
