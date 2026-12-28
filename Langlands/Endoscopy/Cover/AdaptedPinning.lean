import Langlands.Endoscopy.Cover.AdaptedSigns
import Langlands.Endoscopy.TransferFactor.EndoscopicGroup

/-! # Moving a subgroup pinning to the ambient weak Chevalley system -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open Generic Parameter TransferFactor

universe u v w

/-- With the dual torus already identified, simultaneous conjugation by
one torus point makes all simple root maps adapted. -/
def AdaptedPinningStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] (d : GaloisPinningData F K H)
    (I : Type v) [Finite I] (P : SplitPairing F K d.torus I) [P.IsReduced] (b : P.Base)
    (W : Type w) [Group W] (q : W →* (K ≃ₐ[F] K)) (L : MatrixLGroup W)
    (D : PinnedDualGroup P b L) (B : Subgroup (ComplexGL L.n × W))
    (h : DualTits.SimpleLifts L.group b D.torusEmbedding D.rootEmbedding)
    (Z : I → ComplexGL L.n) (y : d.rootIndex → Multiplicative ℂ →* ComplexGL L.n),
    B ≤ L.group → IsWeakChevalley h Z → IsDualGroupData B d q D.torusEmbedding y →
    ∃ t : PinnedDualTorus d,
      let y' := fun i => (MulAut.conj (D.torusEmbedding t)).toMonoidHom.comp (y i)
      IsDualGroupData B d q D.torusEmbedding y' ∧
      IsAdaptedAtOne P Z d.toSplitPinning.base (fun i r => y' i.val (ofAdd r))

end Langlands.Endoscopy.Cover
