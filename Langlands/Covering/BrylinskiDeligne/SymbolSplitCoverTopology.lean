import Langlands.Covering.BrylinskiDeligne.SymbolSplitCoverLocal
import Langlands.Covering.LocalSectionTopology

/-! # Existence and uniqueness of the cover topology for a symbol of bounded exponent

Let `sym : ExponentSymbol F A n` be a Steinberg symbol of bounded exponent over a topological field
`F` with open units, with values in a discrete group `A`, and let `Cover sym S` be the push-out
along it of a cover `S` of `G(F)` by `K₂(F)` (module
`Langlands.Covering.BrylinskiDeligne.SymbolSplitCover`). This module proves that the push-out
carries exactly one cover topology (`existsUnique_isCoverTopology`).

* `coverSection sym S`: the section of the projection `Cover sym S → G(F)` equal to the big-cell
  section `sigma sym S` on the big cell and to a chosen lift elsewhere.
* `localSectionData sym S`: the section as `LocalSectionData`: it is multiplicative near `(1, 1)`
  (`eventually_sigma_mul`) and every conjugation of the cover is compatible with it near `1`
  (`isGood`).
* `exists_isCoverTopology`: the topology `LocalSectionData.topology` of these data is a cover
  topology. It is a group topology for which the projection is a local homeomorphism
  (`LocalSectionData.isTopologicalGroup`, `LocalSectionData.isLocalHomeomorph_projection`), and
  the section tends to `1` at `1` (`LocalSectionData.tendsto_sec`). The root lifts are additive
  and equal to `σ ∘ x_α` (`sigma_rootPoint`), so they are continuous at `0`, hence everywhere.
  The map from the torus cover is a homomorphism that agrees near `1` with `σ` composed with its
  projection (`sigma_torusMap`, `eventually_eq_section`), so it is continuous at `1`, hence
  everywhere.
* `existsUnique_isCoverTopology`: with `isCoverTopology_unique`, the cover topology is unique.
-/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory Topology Filter
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory

namespace Langlands.Covering.BrylinskiDeligne.SymbolSplitCover

open SplitK2Cover SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly LocalSplitCover
open scoped CategoryTheory.MonObj

set_option autoImplicit false

private local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [IsOpenUnits F]
  {A : Type w} [CommGroup A] {n : ℕ} (sym : ExponentSymbol F A n)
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

/-! ### A section of the cover -/

open Classical in
/-- The section of the cover defining its topology: the big-cell section `σ` on the big cell and
an arbitrary lift outside it. -/
def coverSection (g : rationalPoints G) : Cover sym S :=
  if g ∈ bigCell (q := q) (M := M) then sigma sym S g
  else ((extension sym S).rightHom_surjective g).choose

omit [IsTopologicalRing F] [IsOpenUnits F] in
/-- The section lies over the identity of `G(F)`. -/
theorem rightHom_coverSection (g : rationalPoints G) :
    (extension sym S).rightHom (coverSection sym S g) = g := by
  unfold coverSection
  split_ifs with hg
  · exact rightHom_sigma sym S hg
  · exact ((extension sym S).rightHom_surjective g).choose_spec

/-- Near `1` the section is the big-cell section. -/
theorem eventually_coverSection_eq :
    ∀ᶠ g in 𝓝 (1 : rationalPoints G), coverSection sym S g = sigma sym S g := by
  filter_upwards [bigCell_mem_nhds q M] with g hg
  simp only [coverSection, hg, ↓reduceIte]

/-- **The local section data.** The section `coverSection` is multiplicative near `(1, 1)`
(`eventually_sigma_mul`) and commutes near `1` with every conjugation of the cover (`isGood`). -/
def localSectionData :
    letI := isTopologicalGroup_points (G := G) p
    LocalSectionData (extension sym S).rightHom :=
  letI := isTopologicalGroup_points (G := G) p
  { sec := coverSection sym S
    projects := rightHom_coverSection sym S
    eventually_mul := by
      have hm : Tendsto (fun x : rationalPoints G × rationalPoints G => x.1 * x.2)
          (𝓝 ((1 : rationalPoints G), (1 : rationalPoints G))) (𝓝 1) :=
        (continuous_fst.mul continuous_snd).tendsto' _ _ (mul_one 1)
      have h1 : Tendsto (fun x : rationalPoints G × rationalPoints G => x.1)
          (𝓝 ((1 : rationalPoints G), (1 : rationalPoints G))) (𝓝 1) :=
        continuous_fst.tendsto' _ _ rfl
      have h2 : Tendsto (fun x : rationalPoints G × rationalPoints G => x.2)
          (𝓝 ((1 : rationalPoints G), (1 : rationalPoints G))) (𝓝 1) :=
        continuous_snd.tendsto' _ _ rfl
      filter_upwards [eventually_sigma_mul sym S, hm.eventually (eventually_coverSection_eq sym S),
        h1.eventually (eventually_coverSection_eq sym S),
        h2.eventually (eventually_coverSection_eq sym S)] with x hx hm' h1' h2'
      rw [hm', h1', h2', hx]
    sectionConjSubgroup_eq_top := by
      rw [eq_top_iff]
      intro x _
      rw [mem_sectionConjSubgroup]
      filter_upwards [isGood sym S x, eventually_coverSection_eq sym S,
        (tendsto_conj_one p ((extension sym S).rightHom x)).eventually
          (eventually_coverSection_eq sym S)] with g hx hg hg'
      rw [hg, hg', hx] }

/-! ### Existence and uniqueness -/

variable [TopologicalSpace A] [DiscreteTopology A]

/-- **Existence of a cover topology.** The topology of the local section data
`localSectionData` is a cover topology. -/
theorem exists_isCoverTopology :
    ∃ τ : TopologicalSpace (Cover sym S), IsCoverTopology sym S (τ := τ) := by
  have := isTopologicalGroup_points p
  let L := localSectionData sym S
  let τ : TopologicalSpace (Cover sym S) := L.topology
  have hτG : IsTopologicalGroup (Cover sym S) := L.isTopologicalGroup
  have hσ : Tendsto (sigma sym S (q := q) (M := M)) (𝓝 1) (𝓝 1) := by
    refine L.tendsto_sec.congr' ?_
    filter_upwards [eventually_coverSection_eq sym S] with g hg
    exact hg
  refine ⟨τ, ⟨hτG, L.isLocalHomeomorph_projection, fun α => ?_, ?_⟩⟩
  · have h0 : Tendsto (rootLift sym S α) (𝓝 0) (𝓝 1) := by
      have e : rootLift sym S α = fun s => sigma sym S (rootPoint q M α s) :=
        funext fun s => (sigma_rootPoint sym S α s).symm
      rw [e]
      exact hσ.comp ((continuous_rootPoint q M α).tendsto' 0 1 (rootPoint_zero M α))
    refine continuous_iff_continuousAt.2 fun s₀ => ?_
    have h1 : Tendsto (fun t => rootLift sym S α s₀ * rootLift sym S α t) (𝓝 0)
        (𝓝 (rootLift sym S α s₀)) := by
      have h2 := (tendsto_const_nhds (x := rootLift sym S α s₀)).mul h0
      rwa [mul_one] at h2
    rw [ContinuousAt, ← map_add_left_nhds_zero s₀, tendsto_map'_iff]
    exact h1.congr fun t => (rootLift_add sym S α s₀ t).symm
  · have : IsAffine p.torus.toGrp.X.left := TorusSymbol.isAffine_left p.isSplitTorus
    have hTG : IsTopologicalGroup (SymbolTorusCover.Cover sym p.isSplitTorus δ.bisector) :=
      SymbolTorusCover.isTopologicalGroup sym p.isSplitTorus δ.bisector
    refine continuous_of_continuousAt_one (torusLift sym S) ?_
    have hev := eventually_eq_section
      (SymbolTorusCover.groupExtension sym p.isSplitTorus δ.bisector).rightHom
      (SymbolTorusCover.isLocalHomeomorph_rightHom sym p.isSplitTorus δ.bisector)
      (SymbolTorusCover.sectionMap sym p.isSplitTorus δ.bisector)
      (SymbolTorusCover.continuous_sectionMap sym p.isSplitTorus δ.bisector)
      (fun b => SymbolTorusCover.rightHom_sectionMap sym p.isSplitTorus δ.bisector b)
      (SymbolTorusCover.sectionMap_one sym p.isSplitTorus δ.bisector)
    have hf : Tendsto (fun y => sigma sym S (torusMap (p.derivedCoverChoice d π h)
        ((SymbolTorusCover.groupExtension sym p.isSplitTorus δ.bisector).rightHom y))) (𝓝 1)
        (𝓝 1) :=
      hσ.comp (((continuous_torusMap q M).comp
        (SymbolTorusCover.continuous_rightHom sym p.isSplitTorus δ.bisector)).tendsto' 1 1
          (by rw [Function.comp_apply, map_one, torusMap_one]))
    rw [ContinuousAt, map_one]
    refine hf.congr' ?_
    filter_upwards [hev] with y hy
    rw [sigma_torusMap]
    exact congrArg (torusLift sym S) hy.symm

/-- **The cover topology exists and is unique.** -/
theorem existsUnique_isCoverTopology :
    ∃! τ : TopologicalSpace (Cover sym S), IsCoverTopology sym S (τ := τ) := by
  obtain ⟨τ, hτ⟩ := exists_isCoverTopology sym S
  exact ⟨τ, hτ, fun τ' hτ' => isCoverTopology_unique sym S hτ' hτ⟩

end Langlands.Covering.BrylinskiDeligne.SymbolSplitCover
