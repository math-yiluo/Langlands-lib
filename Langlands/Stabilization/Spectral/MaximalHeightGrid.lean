import Langlands.TraceFormula.TwistedDiscrete.RelativeHeightModes
import Langlands.Global.AdelicRelativeCuspidalConstantTerm

/-! # Height profiles on a standard face from the maximal parabolics above it -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

/-- A common finite space for the normalized height modes at each maximal
parabolic above a given parabolic yields a common space at that parabolic.
The product bound applies to all functions satisfying these inclusions. -/
def MaximalHeightGridStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (Q : StandardIndex F G fam.i fam.ν),
    let P := fun j : fam.relativeSimpleRoots Q => fam.omitSimpleRoot j.val
    ∀ W : ∀ j, Submodule ℂ ((fam.relativeSimpleRoots (P j) → ℝ) → ℂ),
      (∀ j, FiniteDimensional ℂ (W j)) →
      ∃ V : Submodule ℂ ((fam.relativeSimpleRoots Q → ℝ) → ℂ),
        FiniteDimensional ℂ V ∧ Module.finrank ℂ V ≤ ∏ j, Module.finrank ℂ (W j) ∧
        ∀ f : ContinuousRationalFunctions F G,
          (∀ j, relativeHeightModes fam (P j) (fam.constantTerm (P j) (evaluate F G f)) ≤ W j) →
          relativeHeightModes fam Q (fam.constantTerm Q (evaluate F G f)) ≤ V

end Langlands.Stabilization.Spectral
