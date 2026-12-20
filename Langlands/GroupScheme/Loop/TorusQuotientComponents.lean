import Langlands.GroupScheme.Loop.NeutralComponents
import Langlands.GroupScheme.Torus.Relative
import Langlands.GroupScheme.SubgroupFunctor

/-! # The component map for an auxiliary extension by a torus quotient -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor IdentityComponent Langlands.Topology

/-- For an exact sequence of smooth affine commutative groups over the geometric
disc with torus quotient, the kernel maps to an open and closed subspace of the
second Picard space. Its component group embeds, with image already obtained
from the relative identity component when the generic fibre is connected. -/
def TorusQuotientComponentsStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (ht : TwistedTorsorStatement.{u})
    (H G C : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
    [IsCommMonObj H.X] [IsCommMonObj G.X] [IsCommMonObj C.X]
    [Smooth H.X.hom] [Smooth G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]
    (i : H ⟶ G) [Mono i.hom.hom] (p : G ⟶ C),
    RelativeTorus.IsTorus C → Smooth p.hom.hom.left → Surjective p.hom.hom.left →
    (∀ (T : Over (Spec (CommRingCat.of (PowerSeries K)))) (g : T ⟶ G.X),
      g ≫ p.hom.hom = 1 ↔ g ∈ (SubgroupFunctor.range i).carrier T) →
    ∀ (P : IndSchemePresentation (grassmannian H)) (Q : IndSchemePresentation (grassmannian G)),
    let A := CommAlgCat.of (CommRingCat.of K) K
    let X := (Picard.functorOfTwists ht H).obj A
    let Y := (Picard.functorOfTwists ht G).obj A
    letI : TopologicalSpace X := P.geometricTopology
    letI : TopologicalSpace Y := Q.geometricTopology
    ∃ f : X →* Y, (∀ z, f z = (mapGroupOfTwists ht i).app A z) ∧
      IsOpen (Set.range f) ∧ ∃ hf : _root_.Topology.IsClosedEmbedding f,
    ∀ [SeparatelyContinuousMul X] [SeparatelyContinuousMul Y],
      Function.Injective (componentMap f hf.continuous) ∧
      ∀ (N : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
        [IsCommMonObj N.X] [Smooth N.X.hom] [IsAffineHom N.X.hom] (j : N ⟶ H),
        IsRelativeIdentityComponent H j →
        ConnectedSpace ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).obj H).X.left →
        ∀ (R : IndSchemePresentation (grassmannian N)), R.FiniteType →
        let Z := (Picard.functorOfTwists ht N).obj A
        letI : TopologicalSpace Z := R.geometricTopology
        ∃ g : Z →* Y, (∀ z, g z = (mapGroupOfTwists ht (j ≫ i)).app A z) ∧
          ∃ hg : Continuous g, ∀ [SeparatelyContinuousMul Z],
            (componentMap f hf.continuous).range = (componentMap g hg).range

end Langlands.GroupScheme.Loop
