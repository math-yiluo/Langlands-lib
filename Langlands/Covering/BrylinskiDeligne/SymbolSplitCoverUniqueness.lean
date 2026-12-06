import Langlands.Covering.BrylinskiDeligne.SymbolSplitCover
import Langlands.Covering.BrylinskiDeligne.LocalSplitCoverBigCell

/-! # Uniqueness of the cover topology for a symbol of bounded exponent

Let `sym : ExponentSymbol F A n` and let `Cover sym S` be the push-out along the symbol of a
cover `S` of `G(F)` by `K₂(F)` (module `Langlands.Covering.BrylinskiDeligne.SymbolSplitCover`).
This module proves that there is at most one cover topology (`IsCoverTopology sym S`).

* `bigCellLift sym S neg pos`: the lifted big-cell map `F^m × T(F) × F^r → Cover sym S`,
  `(a, t, b) ↦ (∏ᵢ x̃_{neg i}(a i)) · t̃ · (∏ᵢ x̃_{pos i}(b i))`, where `x̃_α` is the root lift
  and `t̃` is the image of the distinguished section `SymbolTorusCover.sectionMap` of the cover
  of `T(F)` by `A`. It lies over the big-cell map `bigCellPoint` of `G(F)`
  (`rightHom_bigCellLift`) and is continuous for every cover topology
  (`continuous_bigCellLift`).
* `nhds_one_eq_map_bigCellLift`: for every cover topology, the neighbourhoods of `1` are the
  images of the neighbourhoods of the origin under the lifted big-cell map.
* `isCoverTopology_unique`: two cover topologies coincide.

The proof of `nhds_one_eq_map_bigCellLift` compares the lifted big-cell map `Φ` with a local
inverse of the projection `π` near `1`. Continuity of `Φ` gives one inclusion. For the other,
let `A'` be a set whose preimage under `Φ` is a neighbourhood of the origin and let `e` be a chart
of `π` at `1`. The set `U` of points of the interior of `Φ⁻¹(A')` that `Φ` maps into the source
of `e` is open, and the big-cell map `β = π ∘ Φ` of `G(F)` is an open embedding
(`SplitK2Cover.isOpenEmbedding_bigCellPoint`), so `W = e.source ∩ π⁻¹(β(U))` is an open
neighbourhood of `1`. For `w ∈ W` write `π(w) = β(u)` with `u ∈ U`; then `Φ(u)` and `w` lie in
the source of `e` and have the same image under `π`, so `w = Φ(u) ∈ A'`. Two group topologies
with the same neighbourhoods of `1` coincide (`IsTopologicalGroup.ext`).
-/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory Topology Filter
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Covering.BrylinskiDeligne.SymbolSplitCover

open SplitK2Cover SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly LocalSplitCover
open scoped CategoryTheory.MonObj

set_option autoImplicit false

private local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced

variable {F : Type u} [Field F] [TopologicalSpace F] {A : Type w} [CommGroup A] {n : ℕ}
  (sym : ExponentSymbol F A n)
  {G D C : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup F} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)

/-- The root lift at `0` is `1`. -/
theorem rootLift_zero (α : q.pinning.rootIndex) : rootLift sym S α 0 = 1 := by
  have h0 := SplitK2CoverPushout.rootLift_add S (sym.symbol) α 0 0
  rw [add_zero] at h0
  simpa using h0

/-! ### The lifted big cell -/

section BigCell

variable {m r : ℕ} (neg : Fin m ≃ {a // ¬ q.pinning.base.IsPos a})
  (pos : Fin r ≃ {a // q.pinning.base.IsPos a})

/-- **The lifted big-cell map** `F^m × T(F) × F^r → Cover sym S`,
`(a, t, b) ↦ (∏ᵢ x̃_{neg i}(a i)) · t̃ · (∏ᵢ x̃_{pos i}(b i))`, products in increasing order, where
`t̃` is the image of the distinguished section of the cover of `T(F)` by `A`. -/
def bigCellLift (x : (Fin m → F) × rationalPoints p.torus.toGrp × (Fin r → F)) :
    Cover sym S :=
  (List.ofFn fun i => rootLift sym S (neg i) (x.1 i)).prod *
    torusLift sym S (SymbolTorusCover.sectionMap sym p.isSplitTorus δ.bisector x.2.1) *
    (List.ofFn fun i => rootLift sym S (pos i) (x.2.2 i)).prod

/-- The lifted big-cell map lies over the big-cell map of `G(F)`. -/
theorem rightHom_bigCellLift (x : (Fin m → F) × rationalPoints p.torus.toGrp × (Fin r → F)) :
    (extension sym S).rightHom (bigCellLift sym S neg pos x) = bigCellPoint q M neg pos x := by
  simp only [bigCellLift, map_mul, map_list_prod, List.map_ofFn, Function.comp_def,
    rightHom_rootLift, rightHom_torusLift, SymbolTorusCover.rightHom_sectionMap]
  rfl

/-- The lifted big-cell map sends the origin to `1`. -/
theorem bigCellLift_origin :
    bigCellLift sym S neg pos ((0 : Fin m → F), (1 : rationalPoints p.torus.toGrp),
      (0 : Fin r → F)) = 1 := by
  simp only [bigCellLift, Pi.zero_apply, rootLift_zero, List.ofFn_const, List.prod_replicate,
    one_pow, SymbolTorusCover.sectionMap_one, map_one, mul_one]

variable [IsTopologicalRing F] [IsOpenUnits F] [TopologicalSpace A] [DiscreteTopology A]
  [τ : TopologicalSpace (Cover sym S)]

omit [IsTopologicalRing F] [IsOpenUnits F] [DiscreteTopology A] in
/-- For a cover topology the lifted big-cell map is continuous. -/
theorem continuous_bigCellLift (hτ : IsCoverTopology sym S) :
    letI := torusPointTopology p
    Continuous (bigCellLift sym S neg pos) := by
  let := torusPointTopology p
  have := hτ.isTopologicalGroup
  have : IsAffine p.torus.toGrp.X.left := TorusSymbol.isAffine_left p.isSplitTorus
  have hneg : Continuous fun x : (Fin m → F) × rationalPoints p.torus.toGrp × (Fin r → F) =>
      (List.ofFn fun i => rootLift sym S (neg i) (x.1 i)).prod := by
    simp only [List.ofFn_eq_map]
    exact continuous_list_prod
      (f := fun i (x : (Fin m → F) × rationalPoints p.torus.toGrp × (Fin r → F)) =>
        rootLift sym S (neg i) (x.1 i)) _
      fun i _ => (hτ.continuous_rootLift _).comp ((continuous_apply i).comp continuous_fst)
  have hpos : Continuous fun x : (Fin m → F) × rationalPoints p.torus.toGrp × (Fin r → F) =>
      (List.ofFn fun i => rootLift sym S (pos i) (x.2.2 i)).prod := by
    simp only [List.ofFn_eq_map]
    exact continuous_list_prod
      (f := fun i (x : (Fin m → F) × rationalPoints p.torus.toGrp × (Fin r → F)) =>
        rootLift sym S (pos i) (x.2.2 i)) _
      fun i _ => (hτ.continuous_rootLift _).comp
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  have htor : Continuous fun x : (Fin m → F) × rationalPoints p.torus.toGrp × (Fin r → F) =>
      torusLift sym S (SymbolTorusCover.sectionMap sym p.isSplitTorus δ.bisector x.2.1) :=
    hτ.continuous_torusLift.comp ((SymbolTorusCover.continuous_sectionMap sym p.isSplitTorus
      δ.bisector).comp (continuous_fst.comp continuous_snd))
  exact (hneg.mul htor).mul hpos

omit [DiscreteTopology A] in
/-- **Neighbourhoods of `1`.** For every cover topology, the neighbourhoods of `1` in the cover
are the images of the neighbourhoods of the origin of `F^m × T(F) × F^r` under the lifted
big-cell map. -/
theorem nhds_one_eq_map_bigCellLift (hτ : IsCoverTopology sym S) :
    letI := torusPointTopology p
    𝓝 (1 : Cover sym S) = map (bigCellLift sym S neg pos)
      (𝓝 ((0 : Fin m → F), (1 : rationalPoints p.torus.toGrp), (0 : Fin r → F))) := by
  let := torusPointTopology p
  let := pointTopology G
  have hc := continuous_bigCellLift sym S neg pos hτ
  have hβ := isOpenEmbedding_bigCellPoint q M neg pos
  have hπ := hτ.continuous_rightHom
  refine le_antisymm (fun A hA => ?_) ?_
  · rw [mem_map] at hA
    obtain ⟨e, he1, hfe⟩ := hτ.isLocalHomeomorph_rightHom 1
    let U := interior (bigCellLift sym S neg pos ⁻¹' A) ∩ bigCellLift sym S neg pos ⁻¹' e.source
    have hU : IsOpen U := isOpen_interior.inter (e.open_source.preimage hc)
    have hx0 : ((0 : Fin m → F), (1 : rationalPoints p.torus.toGrp), (0 : Fin r → F)) ∈ U :=
      ⟨mem_interior_iff_mem_nhds.mpr hA, by
        rw [Set.mem_preimage, bigCellLift_origin]
        exact he1⟩
    let W := e.source ∩ (extension sym S).rightHom ⁻¹' (bigCellPoint q M neg pos '' U)
    have hW : IsOpen W := e.open_source.inter ((hβ.isOpenMap U hU).preimage hπ)
    have h1W : (1 : Cover sym S) ∈ W := by
      refine ⟨he1, _, hx0, ?_⟩
      rw [← rightHom_bigCellLift sym S neg pos, bigCellLift_origin]
    refine mem_of_superset (hW.mem_nhds h1W) ?_
    rintro w ⟨hws, x, hxU, hx⟩
    have hxw : bigCellLift sym S neg pos x = w := by
      refine e.injOn hxU.2 hws ?_
      rw [← congrFun hfe, ← congrFun hfe, rightHom_bigCellLift, hx]
    have hxA : x ∈ bigCellLift sym S neg pos ⁻¹' A := interior_subset hxU.1
    rw [← hxw]
    exact hxA
  · have h1 := hc.tendsto ((0 : Fin m → F), (1 : rationalPoints p.torus.toGrp), (0 : Fin r → F))
    rwa [bigCellLift_origin] at h1

end BigCell

variable [IsTopologicalRing F] [IsOpenUnits F] [TopologicalSpace A]

/-- **Uniqueness of the cover topology.** Two cover topologies on the push-out coincide. -/
theorem isCoverTopology_unique {τ τ' : TopologicalSpace (Cover sym S)}
    (hτ : IsCoverTopology sym S (τ := τ)) (hτ' : IsCoverTopology sym S (τ := τ')) : τ = τ' := by
  let neg := (Finite.equivFin {a // ¬ q.pinning.base.IsPos a}).symm
  let pos := (Finite.equivFin {a // q.pinning.base.IsPos a}).symm
  exact IsTopologicalGroup.ext (ArchimedeanSplitCover.IsCoverTopology.isTopologicalGroup (τ := τ) hτ)
    (ArchimedeanSplitCover.IsCoverTopology.isTopologicalGroup (τ := τ') hτ')
    ((nhds_one_eq_map_bigCellLift (τ := τ) sym S neg pos hτ).trans
      (nhds_one_eq_map_bigCellLift (τ := τ') sym S neg pos hτ').symm)

end Langlands.Covering.BrylinskiDeligne.SymbolSplitCover
