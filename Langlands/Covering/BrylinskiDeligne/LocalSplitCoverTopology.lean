import Langlands.Covering.BrylinskiDeligne.LocalSplitCoverLocal
import Langlands.Covering.KazhdanPatterson.LocalSplitTopology
import Langlands.BruhatTits.Unipotent.RationalPointCompactOpen

/-! # The cover topology of the `n`-fold cover

Let `F` be a nonarchimedean local field containing a primitive `n`-th root of unity and let
`Cover hζ S` be the `n`-fold cover of `G(F)` (module
`Langlands.Covering.BrylinskiDeligne.LocalSplitCover`). This module proves
`CoverTopologyStatement`: the cover carries exactly one cover topology.

* `exists_openSubgroup_sigma_mul`: an open subgroup `K` of `G(F)`, inside the big cell, on which
  the big-cell section `σ` is multiplicative. `σ` is multiplicative near `(1, 1)`
  (`eventually_sigma_mul`), and `G(F)` is locally profinite, so van Dantzig's theorem gives `K`.
* `localSplitData`: `σ` restricted to `K` is a local splitting in the sense of
  `KazhdanPatterson.LocalSplitData`; its image is preserved by conjugation near `1` because every
  element of the cover is good (`isGood`).
* `exists_isCoverTopology`: the topology of this local splitting is a cover topology. The root
  lifts are continuous because `σ ∘ x_α = x̃_α`; the map from the torus cover is continuous
  because near `1` it is `σ` composed with the projection to `T(F)`.
* `coverTopologyStatement`: existence, with uniqueness from `isCoverTopology_unique`.
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Topology Filter
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory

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

/-- The topology of `G(F)`. -/
local instance instPointTopologyCover : TopologicalSpace (rationalPoints G) := pointTopology G

/-- The topology of `T(F)`. -/
local instance instTorusPointTopologyCover : TopologicalSpace (rationalPoints p.torus.toGrp) :=
  torusPointTopology p

/-- **An open subgroup on which the section is multiplicative.** There is an open subgroup `K`
of `G(F)` contained in the big cell such that `σ(g g') = σ(g) σ(g')` for `g, g' ∈ K`. -/
theorem exists_openSubgroup_sigma_mul :
    ∃ K : OpenSubgroup (rationalPoints G),
      (K : Set (rationalPoints G)) ⊆ bigCell (q := q) (M := M) ∧
        ∀ g ∈ K, ∀ g' ∈ K, sigma hζ S (g * g') = sigma hζ S g * sigma hζ S g' := by
  have hW := eventually_sigma_mul hζ S
  rw [nhds_prod_eq] at hW
  obtain ⟨W, hW1, hW⟩ := (Filter.eventually_prod_self_iff
    (r := fun g g' : rationalPoints G => sigma hζ S (g * g') = sigma hζ S g * sigma hζ S g')).mp hW
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := p.isConnectedReductive.smooth
  have := isTopologicalGroup_points p
  obtain ⟨K, -, hKW⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig
    (rationalPoints G)).mp (Langlands.BruhatTits.rationalPoint_isLocallyProfinite F G)).2
    (W ∩ bigCell (q := q) (M := M)) (inter_mem hW1 (bigCell_mem_nhds q M))
  exact ⟨K, fun g hg => (hKW hg).2, fun g hg g' hg' => hW g (hKW hg).1 g' (hKW hg').1⟩

/-- **The local splitting.** On an open subgroup `K` of `G(F)` inside the big cell on which `σ`
is multiplicative, `σ` is a splitting of the cover, and its image is locally preserved by
conjugation (every element of the cover is good, `isGood`). -/
def localSplitData (K : OpenSubgroup (rationalPoints G))
    (hKΩ : (K : Set (rationalPoints G)) ⊆ bigCell (q := q) (M := M))
    (hK : ∀ g ∈ K, ∀ g' ∈ K, sigma hζ S (g * g') = sigma hζ S g * sigma hζ S g') :
    Langlands.KazhdanPatterson.LocalSplitData (extension hζ S).rightHom where
  base := K
  lift :=
    { toFun := fun k => sigma hζ S (k : rationalPoints G)
      map_one' := sigma_one hζ S
      map_mul' := fun k k' => hK _ k.2 _ k'.2 }
  projects := fun k => rightHom_sigma hζ S (hKΩ k.2)
  conjugate_range := fun x => by
    have := isTopologicalGroup_points p
    have hmem := Filter.Eventually.and (isGood hζ S x)
      ((tendsto_conj_one p ((extension hζ S).rightHom x)).eventually
        (K.isOpen.mem_nhds K.one_mem))
    refine ⟨Subtype.val ⁻¹' _, continuous_subtype_val.continuousAt.preimage_mem_nhds hmem, ?_⟩
    rintro u ⟨h1, h2⟩
    exact MonoidHom.mem_range.mpr ⟨⟨_, h2⟩, h1⟩

/-- **Existence of a cover topology.** The topology of the local splitting `localSplitData` is a
cover topology. -/
theorem exists_isCoverTopology :
    ∃ τ : TopologicalSpace (Cover hζ S), IsCoverTopology hζ S (τ := τ) := by
  obtain ⟨K, hKΩ, hK⟩ := exists_openSubgroup_sigma_mul hζ S
  have := isTopologicalGroup_points p
  let L := localSplitData hζ S K hKΩ hK
  let τ : TopologicalSpace (Cover hζ S) := L.topology
  have hτG : IsTopologicalGroup (Cover hζ S) := L.isTopologicalGroup
  have hσ : Tendsto (sigma hζ S (q := q) (M := M)) (𝓝 1) (𝓝 1) := by
    rw [L.nhds_one_eq_map_lift]
    have hb : map (Subtype.val : K → rationalPoints G) (𝓝 1) = 𝓝 1 :=
      K.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq 1
    rw [← hb, tendsto_map'_iff]
    exact tendsto_map
  refine ⟨τ, ⟨hτG, L.isLocalHomeomorph_projection, fun α => ?_, ?_⟩⟩
  · have h0 : Tendsto (rootLift hζ S α) (𝓝 0) (𝓝 1) := by
      have e : rootLift hζ S α = fun s => sigma hζ S (rootPoint q M α s) :=
        funext fun s => (sigma_rootPoint hζ S α s).symm
      rw [e]
      exact hσ.comp ((continuous_rootPoint q M α).tendsto' 0 1 (rootPoint_zero M α))
    refine continuous_iff_continuousAt.2 fun s₀ => ?_
    have h1 : Tendsto (fun t => rootLift hζ S α s₀ * rootLift hζ S α t) (𝓝 0)
        (𝓝 (rootLift hζ S α s₀)) := by
      have h2 := (tendsto_const_nhds (x := rootLift hζ S α s₀)).mul h0
      rwa [mul_one] at h2
    rw [ContinuousAt, ← map_add_left_nhds_zero s₀, tendsto_map'_iff]
    exact h1.congr fun t => (rootLift_add hζ S α s₀ t).symm
  · have : IsAffine p.torus.toGrp.X.left := TorusSymbol.isAffine_left p.isSplitTorus
    have hTG : IsTopologicalGroup (LocalTorusCover.Cover hζ p.isSplitTorus δ.bisector) :=
      LocalTorusCover.isTopologicalGroup hζ p.isSplitTorus δ.bisector
    refine continuous_of_continuousAt_one (torusLift hζ S) ?_
    have hev := eventually_eq_section
      (LocalTorusCover.groupExtension hζ p.isSplitTorus δ.bisector).rightHom
      (LocalTorusCover.isLocalHomeomorph_rightHom hζ p.isSplitTorus δ.bisector)
      (LocalTorusCover.sectionMap hζ p.isSplitTorus δ.bisector)
      (LocalTorusCover.continuous_sectionMap hζ p.isSplitTorus δ.bisector)
      (fun b => LocalTorusCover.rightHom_sectionMap hζ p.isSplitTorus δ.bisector b)
      (LocalTorusCover.sectionMap_one hζ p.isSplitTorus δ.bisector)
    have hf : Tendsto (fun y => sigma hζ S (torusMap (p.derivedCoverChoice d π h)
        ((LocalTorusCover.groupExtension hζ p.isSplitTorus δ.bisector).rightHom y))) (𝓝 1)
        (𝓝 1) :=
      hσ.comp (((continuous_torusMap q M).comp
        (LocalTorusCover.continuous_rightHom hζ p.isSplitTorus δ.bisector)).tendsto' 1 1
          (by rw [Function.comp_apply, map_one, torusMap_one]))
    rw [ContinuousAt, map_one]
    refine hf.congr' ?_
    filter_upwards [hev] with y hy
    rw [sigma_torusMap]
    exact congrArg (torusLift hζ S) hy.symm

/-- **The cover topology is unique and exists.** -/
theorem coverTopologyStatement : CoverTopologyStatement.{u, v} := by
  intro F _ _ _ _ n _ hζ G D C _ _ p d π h q CD M Q δ E _ S
  obtain ⟨τ, hτ⟩ := exists_isCoverTopology hζ S
  exact ⟨τ, hτ, fun τ' hτ' => isCoverTopology_unique hζ S hτ' hτ⟩

end Langlands.Covering.BrylinskiDeligne.LocalSplitCover
