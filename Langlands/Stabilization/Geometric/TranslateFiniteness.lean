import Langlands.Stabilization.Geometric.KGroupCentre
import Langlands.Stabilization.Geometric.OrbitalClasses
import Langlands.Stabilization.Geometric.CentralCharacter

/-! # Finitely many central translates of the unipotent set meet a compact set -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

/-- Let `K` be a compact subset of the product over `v ∈ V` of the rational points of
the local components `j v`, with the product of the point topologies. Up to the common
central torus `Z_V`, only finitely many rational central points bounded outside `V`
have a translate of the unipotent set meeting `Z_V K`. -/
def TranslateFinitenessStatement (F : Type u) [Field F] [NumberField F]
    (G : GlobalKGroup F) (C : GlobalCentre G) (Z : GlobalCentralTorus G)
    (V : Finset (Place F)) (j : G.Indices V) (K : Set (G.ComponentPoints V j)) : Prop :=
  letI : ∀ v : V, TopologicalSpace ((G.localGroup v.val).component (j v)).points :=
    fun v => ((G.localGroup v.val).component (j v)).pointTopology
  IsCompact K →
    ∃ s : Finset (rationalPoints C.Z.toGrp), ∀ z ∈ C.boundedOutside V,
      (∃ (t : Z.Points V) (u : G.ComponentPoints V j),
        (∀ v : V, ((G.localGroup v.val).component (j v)).Unipotent (u v)) ∧
        Z.embedAt V j t * C.atIndices V j z * u ∈ K) →
      ∃ w ∈ s, ∃ t : Z.Points V, C.atIndices V j z = Z.embedAt V j t * C.atIndices V j w

end Langlands.Stabilization.Geometric
