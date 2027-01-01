import Langlands.Endoscopy.Cover.PinnedDualGroup
import Langlands.Endoscopy.Cover.Levi.StandardPinning

/-! # The standard inclusion of pinned complex dual groups -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open GroupScheme LocalDuality TransferFactor Parameter Generic

universe u v r w

/-- Realize the standard Levi embedding between two given pinned dual groups in common
    torus coordinates, both algebraically and on complex points in the two matrix models. -/
def LeviDualInclusionStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v} {J : Type r}
    [Finite I] [Finite J] (P : SplitPairing F K S I) (R : SplitPairing F K S J)
    [P.IsReduced] [R.IsReduced] (e : SameTorusRootDatumEmbedding R P) (a : P.Base) (b : R.Base),
    P.toLinearMap = R.toLinearMap → (∀ i ∈ a.support, e.index i ∈ b.support) →
    ∀ {W : Type w} [Group W] (L H : MatrixLGroup W)
      (M : PinnedDualGroup P a L) (G : PinnedDualGroup R b H),
    ∃ (ν : cocharacterLattice G.pinning.torus) (j : M.group ⟶ G.group) (h : L.dual →ₜ* H.dual),
      (∀ i, G.pinning.rootDatum.root' i ν = 0 ↔ G.datum.indexEquiv i ∈ Set.range e.index) ∧
      IsClosedSubgroup j ∧
      (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ G.pinning.inclusion)).IsRepresentedBy j ∧
      Function.Injective h ∧
      (∀ g, (h ⟨M.matrix g, M.matrix_mem_group g⟩).val = G.matrix (rationalPoints.map j g)) ∧
      (∀ t, ∃ ht : M.torusEmbedding t ∈ L.dual, (h ⟨_, ht⟩).val = G.torusEmbedding t) ∧
      ∀ i ∈ a.support, ∀ z, ∃ hz : M.rootEmbedding i z ∈ L.dual,
        (h ⟨_, hz⟩).val = G.rootEmbedding (e.index i) z

end Langlands.Endoscopy.Cover
