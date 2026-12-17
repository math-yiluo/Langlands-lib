import Langlands.GroupScheme.Loop.FrameTranslation
import Langlands.GroupScheme.Loop.CosetComparison
import Langlands.AlgebraicGeometry.IndSchemeTopology
import Langlands.Topology.ComponentGroup

/-! # Geometric components in the loop coset description -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open Langlands.Topology

/-- Loops on a commutative group scheme form a commutative group. -/
scoped instance loopCommGroup {k : CommRingCat.{u}}
    (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))) [IsCommMonObj G.X]
    (A : CommAlgCat.{u} k) : CommGroup ((loop G).obj A) :=
  inferInstanceAs (CommGroup (puncturedSpec A ⟶ G.X))

/-- The topology on geometric loop cosets induced by the Grassmannian. -/
@[instance_reducible] def cosetTopology {K : Type u} [Field K]
    (G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
    [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (P : IndSchemePresentation (grassmannian G)) :
    TopologicalSpace (Cosets G (CommAlgCat.of (CommRingCat.of K) K)) :=
  TopologicalSpace.induced (ofCoset G _) P.geometricTopology

/-- The geometric coset comparison is a homeomorphism, translations are continuous,
and the group of components of commutative loop cosets labels the connected
components of the actual framed torsor functor. -/
def GeometricCosetsStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K]
    (G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
    [Smooth G.X.hom] [IsAffineHom G.X.hom] (P : IndSchemePresentation (grassmannian G)),
    let A := CommAlgCat.of (CommRingCat.of K) K
    letI : TopologicalSpace (Grassmannian G A) := P.geometricTopology
    letI := cosetTopology G P
    IsHomeomorph (ofCoset G A) ∧
    (∀ g : (loop G).obj A, Continuous (translate g)) ∧
    (P.FiniteType → ∀ x : Cosets G A, IsOpen (connectedComponent x)) ∧
    (∀ [IsCommMonObj G.X],
      letI : CommGroup ((loop G).obj A) := loopCommGroup G A
      ∃ ht : SeparatelyContinuousMul (Cosets G A),
      letI := ht
      ∃! e : ComponentGroup (Cosets G A) ≃ _root_.ConnectedComponents (Grassmannian G A),
        ∀ x, e (componentProjection _ x) = _root_.ConnectedComponents.mk (ofCoset G A x))

end Langlands.GroupScheme.Loop
