import Langlands.Covering.BrylinskiDeligne.LocalSplitCover

/-! # Cover topologies for the push-out along a Steinberg symbol; the archimedean case

Let `S : SteinbergTorusCover q M δ E` be a cover of `G(F)` by `K₂(F)` presented by the full
Steinberg group and the bisector cover of the torus, and let `s : F^× × F^× → A` be a Steinberg
symbol with values in a commutative group `A` carrying the discrete topology. The push-out
`SplitK2CoverPushout.Cover S s` is a central extension of `G(F)` by `A`.

* `IsCoverTopology s S`: a topology on the push-out making it a topological group whose
  projection to `G(F)` is a local homeomorphism, with continuous root lifts and a continuous map
  from the cover of `T(F)` with its product topology. Here `G(F)` and `T(F)` carry the
  topologies of rational points of affine schemes over the topological field `F`.
* `continuous_inl`, `IsCoverTopology.continuous_rightHom`, `IsCoverTopology.isOpenMap_rightHom`:
  the inclusion of `A` is continuous; the projection of a cover topology is continuous and open.
* `IsCoverTopology.t2Space`, `IsCoverTopology.locallyCompactSpace`: a cover topology is
  Hausdorff when `F` is, and locally compact when `F` is a Hausdorff, locally compact topological
  ring.
* `ArchimedeanCoverTopologyStatement`: for a field `F` with `RCLike F` (the real or the complex
  numbers), a finite `A` and a continuous Steinberg symbol, there is exactly one cover topology.
  It is stated here and not proved.
-/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory Topology
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne.ArchimedeanSplitCover

open SplitK2Cover SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly

set_option autoImplicit false

attribute [local instance] TorusSymbol.coefficientAction

local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced

variable {F : Type u} [Field F] [TopologicalSpace F]
  {A : Type w} [CommGroup A] [TopologicalSpace A] [DiscreteTopology A] (s : SteinbergSymbol F A)
  {G D C : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup F} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)

/-- **Cover topologies.** A topology on the push-out of `S` along `s` is a cover topology when
the push-out is a topological group, the projection to `G(F)` is a local homeomorphism, the
root lifts `t ↦ x̃_α(t)` are continuous on `F`, and the map from the cover of `T(F)` by `A`, with
its product topology, is continuous. -/
structure IsCoverTopology [τ : TopologicalSpace (SplitK2CoverPushout.Cover S s)] : Prop where
  isTopologicalGroup : IsTopologicalGroup (SplitK2CoverPushout.Cover S s)
  isLocalHomeomorph_rightHom :
    letI := LocalSplitCover.pointTopology G
    IsLocalHomeomorph (SplitK2CoverPushout.extension S s).rightHom
  continuous_rootLift (α : q.pinning.rootIndex) :
    Continuous (SplitK2CoverPushout.rootLift S s α)
  continuous_torusLift :
    letI := LocalSplitCover.torusPointTopology p
    Continuous (SplitK2CoverPushout.torusLift S s)

omit [TopologicalSpace F] in
/-- The inclusion of the discrete group `A` is continuous for every topology on the push-out. -/
theorem continuous_inl [TopologicalSpace (SplitK2CoverPushout.Cover S s)] :
    Continuous (SplitK2CoverPushout.extension S s).inl :=
  continuous_of_discreteTopology

section Consequences

variable {s S} [TopologicalSpace (SplitK2CoverPushout.Cover S s)]

omit [DiscreteTopology A] in
/-- The projection of a cover topology is continuous. -/
theorem IsCoverTopology.continuous_rightHom (hτ : IsCoverTopology s S) :
    letI := LocalSplitCover.pointTopology G
    Continuous (SplitK2CoverPushout.extension S s).rightHom := by
  let := LocalSplitCover.pointTopology G
  exact hτ.isLocalHomeomorph_rightHom.continuous

omit [DiscreteTopology A] in
/-- The projection of a cover topology is open. -/
theorem IsCoverTopology.isOpenMap_rightHom (hτ : IsCoverTopology s S) :
    letI := LocalSplitCover.pointTopology G
    IsOpenMap (SplitK2CoverPushout.extension S s).rightHom := by
  let := LocalSplitCover.pointTopology G
  exact hτ.isLocalHomeomorph_rightHom.isOpenMap

omit [DiscreteTopology A] in
/-- Over a Hausdorff topological field a cover topology is Hausdorff. -/
theorem IsCoverTopology.t2Space [T2Space F] (hτ : IsCoverTopology s S) :
    T2Space (SplitK2CoverPushout.Cover S s) := by
  let := LocalSplitCover.pointTopology G
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  have := hτ.isTopologicalGroup
  obtain ⟨e, he1, hfe⟩ := hτ.isLocalHomeomorph_rightHom 1
  have hf : Continuous (SplitK2CoverPushout.extension S s).rightHom := hτ.continuous_rightHom
  refine IsTopologicalGroup.t2Space_of_one_sep fun x hx => ?_
  by_cases hfx : (SplitK2CoverPushout.extension S s).rightHom x = 1
  · refine ⟨e.source, e.open_source.mem_nhds he1, fun hxs => hx ?_⟩
    have h1 : e x = e 1 := by
      rw [← congrFun hfe x, ← congrFun hfe 1, hfx, map_one]
    exact e.injOn hxs he1 h1
  · refine ⟨(SplitK2CoverPushout.extension S s).rightHom ⁻¹'
      {(SplitK2CoverPushout.extension S s).rightHom x}ᶜ,
      (isOpen_compl_singleton.preimage hf).mem_nhds ?_, fun hx' => hx' rfl⟩
    rw [Set.mem_preimage, Set.mem_compl_singleton_iff, map_one]
    exact fun h1 => hfx h1.symm

omit [DiscreteTopology A] in
/-- Over a Hausdorff, locally compact topological field a cover topology is locally compact. -/
theorem IsCoverTopology.locallyCompactSpace [IsTopologicalRing F] [T2Space F]
    [LocallyCompactSpace F] (hτ : IsCoverTopology s S) :
    LocallyCompactSpace (SplitK2CoverPushout.Cover S s) := by
  let := LocalSplitCover.pointTopology G
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := p.isConnectedReductive.smooth
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have := hτ.isTopologicalGroup
  obtain ⟨e, he1, -⟩ := hτ.isLocalHomeomorph_rightHom 1
  obtain ⟨K, hK, hKi, hKt⟩ := exists_compact_subset e.open_target (e.map_source he1)
  refine (hK.image_of_continuousOn (e.continuousOn_symm.mono hKt)).locallyCompactSpace_of_mem_nhds_of_group
    (x := 1) ?_
  refine Filter.mem_of_superset ((e.isOpen_inter_preimage isOpen_interior).mem_nhds ⟨he1, hKi⟩) ?_
  rintro z ⟨hz, hzK⟩
  exact ⟨e z, interior_subset hzK, e.left_inv hz⟩

end Consequences

/-! ### The statement -/

/-- **The topology of the covers of `G(ℝ)` and `G(ℂ)`.** For every field `F` with `RCLike F`
(the real or the complex numbers), every finite
commutative group `A` with the discrete topology, every Steinberg symbol `s` on `Fˣ` with values
in `A` that is continuous on `Fˣ × Fˣ`, and every cover `S` of `G(F)` by `K₂(F)` presented by the
full Steinberg group and the bisector cover of the torus, the push-out of `S` along `s` carries
exactly one cover topology. -/
def ArchimedeanCoverTopologyStatement : Prop :=
  ∀ {F : Type u} [RCLike F] {A : Type w} [CommGroup A] [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] (s : SteinbergSymbol F A),
    Continuous (fun x : Fˣ × Fˣ => s x.1 x.2) →
    ∀ {G D C : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
      {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
      {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
      {M : CD.toChevalleyData.ChevGroup F} {Q : WeylInvariantQuadraticForm p}
      {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E),
      ∃! τ : TopologicalSpace (SplitK2CoverPushout.Cover S s), IsCoverTopology s S (τ := τ)

end Langlands.Covering.BrylinskiDeligne.ArchimedeanSplitCover
