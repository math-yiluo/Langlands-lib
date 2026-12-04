import Langlands.GroupScheme.SimplyConnected.DerivedCoverPinning
import Langlands.GroupScheme.MatrixRepresentation.TorusEquivariantAdditive

/-! # Ambient torus equivariance of additive maps into the simply connected derived cover

For a pinned split connected reductive group `G` with pinned torus `T`, its actual simply
connected derived cover `C → D → G`, and a split pinning of `C` on the full preimage of `T`
whose roots are matched with those of `G`, the proposition below says the following. An
additive map into `C`, equivariant for the pinned torus of `C` with a root, becomes
equivariant for `T` with the matched root of `G` after composing with `C → D → G`.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.SplitPinning

/-- Let `p` be a split pinning of `G` over a field `k`, let `C → D → G` be the actual simply
connected derived cover, and let `q` be a split pinning of `C` on the full preimage of the
pinned torus of `p`, with root indices matched by `q.indexEquiv`. Let `x : 𝔾ₐ → C` be a
homomorphism satisfying the all-test conjugation law for the pinned torus of `C` and the root
`α` of index `a`. Then `x` followed by `C → D → G` satisfies the all-test conjugation law for
the pinned torus of `G` and the root of `G` of index `q.indexEquiv a`. -/
def DerivedCoverRootEquivarianceStatement : Prop :=
  ∀ (k : Type u) [Field k] (G D C : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] (p : SplitPinning G) (d : D ⟶ G)
    (π : C ⟶ D) (h : IsSimplyConnectedDerivedCover d π) (q : p.DerivedCoverPinning d π h)
    (a : q.pinning.rootIndex) (x : VectorGroup.groupScheme (CommRingCat.of k) 1 ⟶ C),
    VectorGroup.IsTorusEquivariant q.pinning.inclusion x (q.pinning.rootDatum.root a) →
      VectorGroup.IsTorusEquivariant p.inclusion (x ≫ π ≫ d)
        (p.rootDatum.root (q.indexEquiv a))

end Langlands.GroupScheme.SplitPinning
