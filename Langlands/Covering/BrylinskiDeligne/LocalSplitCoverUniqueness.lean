import Langlands.Covering.BrylinskiDeligne.LocalSplitCoverBigCell

/-! # Uniqueness of the cover topology

Let `F` be a nonarchimedean local field containing a primitive `n`-th root of unity and let
`Cover hζ S` be the `n`-fold cover of `G(F)` (module
`Langlands.Covering.BrylinskiDeligne.LocalSplitCover`). This module proves that there is at most
one cover topology (`IsCoverTopology`).

* `bigCellLift hζ S neg pos`: the lifted big-cell map `F^m × T(F) × F^n → Cover hζ S`,
  `(a, t, b) ↦ (∏ᵣ x̃_{neg r}(a r)) · t̃ · (∏ᵣ x̃_{pos r}(b r))`, where `x̃_α` is the root lift
  and `t̃` is the image of the distinguished section `LocalTorusCover.sectionMap` of the
  `n`-fold cover of `T(F)`. It lies over the big-cell map of `G(F)`
  (`rightHom_bigCellLift`).
* `nhds_one_eq_map_bigCellLift`: for every cover topology, the neighbourhoods of `1` are the
  image of the neighbourhoods of the origin under the lifted big-cell map.
* `isCoverTopology_unique`: two cover topologies coincide.

The proof of `nhds_one_eq_map_bigCellLift` compares the lifted big-cell map `Φ` with a local
inverse of the projection `π` near `1`. The map `Φ` is continuous for every cover topology,
which gives one inclusion. For the other, let `A` be a set whose preimage under `Φ` is a
neighbourhood of the origin and let `e` be a chart of `π` at `1`. The set `U` of points of the
interior of `Φ⁻¹(A)` that `Φ` maps into the source of `e` is open, and the big-cell map
`β = π ∘ Φ` of `G(F)` is an open embedding (`SplitK2Cover.isOpenEmbedding_bigCellPoint`), so
`W = e.source ∩ π⁻¹(β(U))` is an open neighbourhood of `1`. For `w ∈ W` write `π(w) = β(u)` with
`u ∈ U`; then `Φ(u)` and `w` both lie in the source of `e` and have the same image under `π`,
so `w = Φ(u) ∈ A`. Two group topologies with the same neighbourhoods of `1` coincide
(`IsTopologicalGroup.ext`).
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Topology Filter
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Covering.BrylinskiDeligne.LocalSplitCover

open SplitK2Cover SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly
open scoped CategoryTheory.MonObj

set_option autoImplicit false

private local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  {G D C : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup F} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)

/-- The root lift at `0` is `1`. -/
theorem rootLift_zero (α : q.pinning.rootIndex) : rootLift hζ S α 0 = 1 := by
  have h0 := SplitK2CoverPushout.rootLift_add S (hilbertNormResidueSteinbergSymbol hζ) α 0 0
  rw [add_zero] at h0
  simpa using h0

/-! ### The lifted big cell -/

section BigCell

variable {m r : ℕ} (neg : Fin m ≃ {a // ¬ q.pinning.base.IsPos a})
  (pos : Fin r ≃ {a // q.pinning.base.IsPos a})

/-- **The lifted big-cell map** `F^m × T(F) × F^r → Cover hζ S`,
`(a, t, b) ↦ (∏ᵢ x̃_{neg i}(a i)) · t̃ · (∏ᵢ x̃_{pos i}(b i))`, products in increasing order, where
`t̃` is the image of the distinguished section of the `n`-fold cover of `T(F)`. -/
def bigCellLift (x : (Fin m → F) × rationalPoints p.torus.toGrp × (Fin r → F)) :
    Cover hζ S :=
  (List.ofFn fun i => rootLift hζ S (neg i) (x.1 i)).prod *
    torusLift hζ S (LocalTorusCover.sectionMap hζ p.isSplitTorus δ.bisector x.2.1) *
    (List.ofFn fun i => rootLift hζ S (pos i) (x.2.2 i)).prod

/-- The lifted big-cell map lies over the big-cell map of `G(F)`. -/
theorem rightHom_bigCellLift (x : (Fin m → F) × rationalPoints p.torus.toGrp × (Fin r → F)) :
    (extension hζ S).rightHom (bigCellLift hζ S neg pos x) = bigCellPoint q M neg pos x := by
  simp only [bigCellLift, map_mul, map_list_prod, List.map_ofFn, Function.comp_def,
    rightHom_rootLift, rightHom_torusLift, LocalTorusCover.rightHom_sectionMap]
  rfl

/-- The lifted big-cell map sends the origin to `1`. -/
theorem bigCellLift_origin :
    bigCellLift hζ S neg pos ((0 : Fin m → F), (1 : rationalPoints p.torus.toGrp),
      (0 : Fin r → F)) = 1 := by
  simp only [bigCellLift, Pi.zero_apply, rootLift_zero, List.ofFn_const, List.prod_replicate,
    one_pow, LocalTorusCover.sectionMap_one, map_one, mul_one]

variable [τ : TopologicalSpace (Cover hζ S)]

/-- For a cover topology the lifted big-cell map is continuous. -/
theorem continuous_bigCellLift (hτ : IsCoverTopology hζ S) :
    letI := torusPointTopology p
    Continuous (bigCellLift hζ S neg pos) := by
  let := torusPointTopology p
  have := hτ.isTopologicalGroup
  have : IsAffine p.torus.toGrp.X.left := TorusSymbol.isAffine_left p.isSplitTorus
  have hneg : Continuous fun x : (Fin m → F) × rationalPoints p.torus.toGrp × (Fin r → F) =>
      (List.ofFn fun i => rootLift hζ S (neg i) (x.1 i)).prod := by
    simp only [List.ofFn_eq_map]
    exact continuous_list_prod
      (f := fun i (x : (Fin m → F) × rationalPoints p.torus.toGrp × (Fin r → F)) =>
        rootLift hζ S (neg i) (x.1 i)) _
      fun i _ => (hτ.continuous_rootLift _).comp ((continuous_apply i).comp continuous_fst)
  have hpos : Continuous fun x : (Fin m → F) × rationalPoints p.torus.toGrp × (Fin r → F) =>
      (List.ofFn fun i => rootLift hζ S (pos i) (x.2.2 i)).prod := by
    simp only [List.ofFn_eq_map]
    exact continuous_list_prod
      (f := fun i (x : (Fin m → F) × rationalPoints p.torus.toGrp × (Fin r → F)) =>
        rootLift hζ S (pos i) (x.2.2 i)) _
      fun i _ => (hτ.continuous_rootLift _).comp
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  have htor : Continuous fun x : (Fin m → F) × rationalPoints p.torus.toGrp × (Fin r → F) =>
      torusLift hζ S (LocalTorusCover.sectionMap hζ p.isSplitTorus δ.bisector x.2.1) :=
    hτ.continuous_torusLift.comp ((LocalTorusCover.continuous_sectionMap hζ p.isSplitTorus
      δ.bisector).comp (continuous_fst.comp continuous_snd))
  exact (hneg.mul htor).mul hpos

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- The units of a nonarchimedean local field form an open set. -/
theorem isOpenUnits_localField [ValuativeRel F] [IsNonarchimedeanLocalField F] :
    IsOpenUnits F := by
  let := IsTopologicalAddGroup.rightUniformSpace F
  have := isUniformAddGroup_of_addCommGroup (G := F)
  exact inferInstance

/-- **Neighbourhoods of `1`.** For every cover topology, the neighbourhoods of `1` in the cover
are the images of the neighbourhoods of the origin of `F^m × T(F) × F^r` under the lifted
big-cell map. -/
theorem nhds_one_eq_map_bigCellLift (hτ : IsCoverTopology hζ S) :
    letI := torusPointTopology p
    𝓝 (1 : Cover hζ S) = map (bigCellLift hζ S neg pos)
      (𝓝 ((0 : Fin m → F), (1 : rationalPoints p.torus.toGrp), (0 : Fin r → F))) := by
  let := torusPointTopology p
  let := pointTopology G
  have := isOpenUnits_localField (F := F)
  have hc := continuous_bigCellLift hζ S neg pos hτ
  have hβ := isOpenEmbedding_bigCellPoint q M neg pos
  have hπ := hτ.continuous_rightHom
  refine le_antisymm (fun A hA => ?_) ?_
  · rw [mem_map] at hA
    obtain ⟨e, he1, hfe⟩ := hτ.isLocalHomeomorph_rightHom 1
    let U := interior (bigCellLift hζ S neg pos ⁻¹' A) ∩ bigCellLift hζ S neg pos ⁻¹' e.source
    have hU : IsOpen U := isOpen_interior.inter (e.open_source.preimage hc)
    have hx0 : ((0 : Fin m → F), (1 : rationalPoints p.torus.toGrp), (0 : Fin r → F)) ∈ U :=
      ⟨mem_interior_iff_mem_nhds.mpr hA, by
        rw [Set.mem_preimage, bigCellLift_origin]
        exact he1⟩
    let W := e.source ∩ (extension hζ S).rightHom ⁻¹' (bigCellPoint q M neg pos '' U)
    have hW : IsOpen W := e.open_source.inter ((hβ.isOpenMap U hU).preimage hπ)
    have h1W : (1 : Cover hζ S) ∈ W := by
      refine ⟨he1, _, hx0, ?_⟩
      rw [← rightHom_bigCellLift hζ S neg pos, bigCellLift_origin]
    refine mem_of_superset (hW.mem_nhds h1W) ?_
    rintro w ⟨hws, x, hxU, hx⟩
    have hxw : bigCellLift hζ S neg pos x = w := by
      refine e.injOn hxU.2 hws ?_
      rw [← congrFun hfe, ← congrFun hfe, rightHom_bigCellLift, hx]
    have hxA : x ∈ bigCellLift hζ S neg pos ⁻¹' A := interior_subset hxU.1
    rw [← hxw]
    exact hxA
  · have h1 := hc.tendsto ((0 : Fin m → F), (1 : rationalPoints p.torus.toGrp), (0 : Fin r → F))
    rwa [bigCellLift_origin] at h1

end BigCell

/-- **Uniqueness of the cover topology.** Two cover topologies on the `n`-fold cover coincide. -/
theorem isCoverTopology_unique {τ τ' : TopologicalSpace (Cover hζ S)}
    (hτ : IsCoverTopology hζ S (τ := τ)) (hτ' : IsCoverTopology hζ S (τ := τ')) : τ = τ' := by
  let neg := (Finite.equivFin {a // ¬ q.pinning.base.IsPos a}).symm
  let pos := (Finite.equivFin {a // q.pinning.base.IsPos a}).symm
  exact IsTopologicalGroup.ext (IsCoverTopology.isTopologicalGroup (τ := τ) hτ)
    (IsCoverTopology.isTopologicalGroup (τ := τ') hτ')
    ((nhds_one_eq_map_bigCellLift (τ := τ) hζ S neg pos hτ).trans
      (nhds_one_eq_map_bigCellLift (τ := τ') hζ S neg pos hτ').symm)

end Langlands.Covering.BrylinskiDeligne.LocalSplitCover
