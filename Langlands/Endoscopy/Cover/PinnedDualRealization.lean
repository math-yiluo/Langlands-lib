import Langlands.Endoscopy.Cover.PinnedDualCentralizer
import Langlands.Endoscopy.Cover.PinnedDualContinuity
import Langlands.Endoscopy.Cover.PinnedDualGroupBraid
import Langlands.Endoscopy.Cover.PinnedDualGroupRootsForward
import Langlands.Endoscopy.Cover.PinnedDualWeilSection

/-! # Matrix realizations of algebraic pinnings

A pinned action on a complex dual group supplies the splitting, the normalized
simple lifts and the continuity needed for the cover construction. For the
root datum of a rational splitting the Weyl correction disappears.
-/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open LocalDuality TransferFactor Parameter Generic

universe u v w

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
  {P : SplitPairing F K T I} {b : P.Base}
  {W : Type w} [Group W] [TopologicalSpace W] {q : W →ₜ* (K ≃ₐ[F] K)}
  {L : MatrixLGroup W} {s : W → ComplexGL L.n}

/-- The matrices of a pinned complex dual group with compatible Weil section
realize the pinned data of the cover construction. -/
theorem IsPinnedWeilSection.isPinnedRealization {D : PinnedDualGroup P b L}
    (hs : IsPinnedWeilSection P b L q D s) :
    IsPinnedRealization P b q L D.torusEmbedding D.rootEmbedding s :=
  PinnedDualGroup.isPinnedRealization PinnedDualGroup.centralizer PinnedDualGroup.roots
    PinnedDualGroup.simpleTitsExists PinnedDualGroup.simpleTitsUnique PinnedDualGroup.braid
    PinnedDualGroup.continuity PinnedDualGroup.weilSection D hs

/-- The same conclusion for matrix maps equipped with an existential algebraic pinning. -/
theorem IsPinnedSplitting.isPinnedRealization {j : SplitDual F K T →* ComplexGL L.n}
    {x : I → Multiplicative ℂ →* ComplexGL L.n} (h : IsPinnedSplitting P b q L j x s) :
    IsPinnedRealization P b q L j x s := by
  obtain ⟨D, hs, rfl, rfl⟩ := h
  exact hs.isPinnedRealization

/-- Over a rational splitting the matrices satisfy the Langlands–Shelstad
torus action without a Weyl correction. -/
theorem IsPinnedSplitting.toLGroupSplitting
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {d : GaloisPinningData F K G}
    {j : SplitDual F K d.torus →* ComplexGL L.n}
    {x : d.rootIndex → Multiplicative ℂ →* ComplexGL L.n}
    (h : IsPinnedSplitting d.toSplitPinning.rootDatum d.toSplitPinning.base q L j x s)
    (hrat : IsRationalSplitting d) :
    IsLGroupSplitting L.group d q.toMonoidHom j x s :=
  PinnedDualGroup.isLGroupSplitting_of_isPinnedRealization hrat h.isPinnedRealization

end Langlands.Endoscopy.Cover
