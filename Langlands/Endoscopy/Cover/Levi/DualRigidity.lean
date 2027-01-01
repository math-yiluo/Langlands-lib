import Langlands.Endoscopy.Cover.PinnedDualGroup
import Langlands.GroupScheme.Reductive.RootDatumSubgroupCoroots

/-! # Uniqueness of a homomorphism respecting the inherited pinning -/

open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open GroupScheme LocalDuality TransferFactor Parameter Generic

universe u v r w

/-- The prescribed common torus and normalized simple-root maps determine the homomorphism
    on the full matrix dual. No continuity or injectivity hypothesis is needed for uniqueness. -/
def LeviDualRigidityStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v} {J : Type r}
    (P : SplitPairing F K S I) (R : SplitPairing F K S J)
    (e : SameTorusRootDatumEmbedding R P) (a : P.Base) (b : R.Base),
    P.toLinearMap = R.toLinearMap → (∀ i ∈ a.support, e.index i ∈ b.support) →
    ∀ {W : Type w} [Group W] (L H : MatrixLGroup W)
      (M : PinnedDualGroup P a L) (G : PinnedDualGroup R b H),
    let aligned := fun h : L.dual →* H.dual =>
      (∀ t, ∃ ht : M.torusEmbedding t ∈ L.dual, (h ⟨_, ht⟩).val = G.torusEmbedding t) ∧
      ∀ i ∈ a.support, ∀ z, ∃ hz : M.rootEmbedding i z ∈ L.dual,
        (h ⟨_, hz⟩).val = G.rootEmbedding (e.index i) z
    ∀ h k, aligned h → aligned k → h = k

end Langlands.Endoscopy.Cover
