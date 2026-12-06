import Langlands.Covering.BrylinskiDeligne.LocalSplitCoverSigma
import Langlands.GaloisCohomology.Local.Arithmetic.Powers

/-! # Local equivariance of the big-cell section

Let `σ = sigma hζ S` be the big-cell section of the `n`-fold cover `Cover hζ S` of `G(F)`
(module `Langlands.Covering.BrylinskiDeligne.LocalSplitCoverSigma`). This module shows that `σ`
is multiplicative near `(1, 1)`.

* `sigma_rootPoint`, `sigma_torusMap`, `sigma_one`: `σ` is the root lift on root subgroups and
  the distinguished section on the torus.
* `IsGood x`: near `1`, `σ(π(x) g π(x)⁻¹) = x σ(g) x⁻¹`. The good elements form a subgroup
  (`goodSubgroup`), and `isGood`: every element of the cover is good. The root lifts of `±α_i`
  are good by the rank-one exchanges on the big cell, all root lifts by Weyl conjugation
  (`RootPairing.Base.induction_reflect`), and elements over `T(F)` because they commute with the
  distinguished section on the open subgroup of `n`-th powers.
* `IsLeftCompatible α`: `σ(x_α(c) g) = x̃_α(c) σ(g)` for `(c, g)` near `(0, 1)`.
  `isLeftCompatible`: every root is left compatible (negative roots exactly, simple roots by the
  rank-one exchange, all roots by conjugation with the good elements `ñ_i`).
* `eventually_sigma_prod_mul`: the same for ordered products of root points.
* `eventually_sigma_mul`: `σ(g h) = σ(g) σ(h)` for `(g, h)` near `(1, 1)`.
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

/-! ### Topological preliminaries -/

section Basic

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- `G(F)` is a topological group. -/
theorem isTopologicalGroup_points (P : SplitPinning G) :
    @IsTopologicalGroup (rationalPoints G) (pointTopology G) _ := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  exact Langlands.AlgebraicGeometry.PointTopology.rationalPoint_isTopologicalGroup F G

/-- `T(F)` is a topological group. -/
theorem isTopologicalGroup_torusPoints (P : SplitPinning G) :
    @IsTopologicalGroup (rationalPoints P.torus.toGrp) (torusPointTopology P) _ := by
  have : Smooth P.torus.toGrp.X.hom := P.isSplitTorus.smooth
  have : IsAffine P.torus.toGrp.X.left := TorusSymbol.isAffine_left P.isSplitTorus
  exact Langlands.AlgebraicGeometry.PointTopology.rationalPoint_isTopologicalGroup F P.torus.toGrp

/-- A section of a local homeomorphism of topological groups through `1` is inverse to it near
`1`. -/
theorem eventually_eq_section {E B : Type*} [Group E] [Group B] [TopologicalSpace E]
    [TopologicalSpace B] [IsTopologicalGroup E] (f : E →* B) (hf : IsLocalHomeomorph f)
    (s : B → E) (hs : Continuous s) (hfs : ∀ b, f (s b) = b) (hs1 : s 1 = 1) :
    ∀ᶠ y in 𝓝 (1 : E), y = s (f y) := by
  obtain ⟨e, he1, hfe⟩ := hf 1
  have hψ : Tendsto (fun y => y⁻¹ * s (f y)) (𝓝 1) (𝓝 1) := by
    have hc : Continuous fun y => y⁻¹ * s (f y) := continuous_inv.mul (hs.comp hf.continuous)
    have h1 : (1 : E)⁻¹ * s (f 1) = 1 := by rw [inv_one, one_mul, map_one, hs1]
    exact hc.tendsto' 1 1 h1
  filter_upwards [hψ.eventually (e.open_source.mem_nhds he1)] with y hy
  have h1 : y⁻¹ * s (f y) = 1 := by
    refine e.injOn hy he1 ?_
    rw [← congrFun hfe, ← congrFun hfe, map_mul, map_inv, hfs, inv_mul_cancel, map_one]
  exact inv_mul_eq_one.mp h1

/-- Values near `1` of a function tending to `1` are `n`-th powers of units, for `n` invertible in
the local field `F`. -/
theorem eventually_eq_pow {n : ℕ} (hn : (n : F) ≠ 0) {X : Type*} {l : Filter X} {f : X → F}
    (hf : Tendsto f l (𝓝 1)) : ∀ᶠ x in l, ∃ z : Fˣ, f x = ((z ^ n : Fˣ) : F) := by
  have := isOpenUnits_localField (F := F)
  let N : Set F := Units.val '' ((powMonoidHom n : Fˣ →* Fˣ).range : Set Fˣ)
  have hN : IsOpen N := IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap _
    (GaloisCohomology.Local.isOpen_range_powMonoidHom hn)
  have h1 : (1 : F) ∈ N := ⟨1, one_mem _, Units.val_one⟩
  filter_upwards [hf.eventually (hN.mem_nhds h1)] with x hx
  obtain ⟨u, ⟨z, hz⟩, hu⟩ := hx
  exact ⟨z, by rw [← hu, ← hz]; rfl⟩

/-- In a root pairing, the reflection of `s_k(j)` in itself is `s_k` of the reflection of `j` in
itself (both are the root `-s_k(α_j)`). -/
theorem reflectionPerm_self_reflectionPerm {κ R X Y : Type*} [CommRing R] [AddCommGroup X]
    [Module R X] [AddCommGroup Y] [Module R Y] (P : RootPairing κ R X Y) (j k : κ) :
    P.reflectionPerm (P.reflectionPerm k j) (P.reflectionPerm k j) =
      P.reflectionPerm k (P.reflectionPerm j j) := by
  apply P.root.injective
  rw [P.root_reflectionPerm (P.reflectionPerm k j) (P.reflectionPerm k j), P.reflection_apply_self,
    P.root_reflectionPerm k j, P.root_reflectionPerm k (P.reflectionPerm j j),
    P.root_reflectionPerm j j, P.reflection_apply_self, map_neg]

/-- In a root pairing, reflecting the negative root `s_j(j)` in itself gives back `j`. -/
theorem reflectionPerm_self_self {κ R X Y : Type*} [CommRing R] [AddCommGroup X]
    [Module R X] [AddCommGroup Y] [Module R Y] (P : RootPairing κ R X Y) (j : κ) :
    P.reflectionPerm (P.reflectionPerm j j) (P.reflectionPerm j j) = j := by
  apply P.root.injective
  rw [P.root_reflectionPerm (P.reflectionPerm j j) (P.reflectionPerm j j), P.reflection_apply_self,
    P.root_reflectionPerm j j, P.reflection_apply_self, neg_neg]

end Basic

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  {G D C : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup F} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)

/-- The topology of `G(F)`. -/
local instance instPointTopology : TopologicalSpace (rationalPoints G) := pointTopology G

/-- The topology of `T(F)`. -/
local instance instTorusPointTopology : TopologicalSpace (rationalPoints p.torus.toGrp) :=
  torusPointTopology p

/-! ### Coordinates on the big cell -/

section Cell

variable (q M)

/-- The domain `F^m × T(F) × F^r` of the big-cell map. -/
abbrev CellDomain : Type _ :=
  (Fin (negList q).length → F) × rationalPoints p.torus.toGrp × (Fin (posList q).length → F)

/-- The big-cell map `(a, t, b) ↦ (∏ x_{-}(a)) · t · (∏ x_{+}(b))` for the height orders. -/
abbrev cellPoint : CellDomain q → rationalPoints G :=
  bigCellPoint q M (negOrder q) (posOrder q)

/-- The origin of the domain of the big-cell map. -/
abbrev cellOrigin : CellDomain q := (0, 1, 0)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem cellPoint_eq (x : CellDomain q) :
    cellPoint q M x = (List.ofFn fun r => rootPoint q M (negOrder q r) (x.1 r)).prod *
      torusMap (p.derivedCoverChoice d π h) x.2.1 *
        (List.ofFn fun r => rootPoint q M (posOrder q r) (x.2.2 r)).prod :=
  rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffineHom C.X.hom] in
theorem torusMap_one :
    torusMap (p.derivedCoverChoice d π h) (1 : rationalPoints p.torus.toGrp) = 1 :=
  map_one _

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffineHom C.X.hom] in
theorem torusMap_mul (t₁ t₂ : rationalPoints p.torus.toGrp) :
    torusMap (p.derivedCoverChoice d π h) (t₁ * t₂ : rationalPoints p.torus.toGrp) =
      torusMap (p.derivedCoverChoice d π h) t₁ * torusMap (p.derivedCoverChoice d π h) t₂ :=
  map_mul _ t₁ t₂

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffineHom C.X.hom] in
theorem torusMap_pow (t : rationalPoints p.torus.toGrp) (k : ℕ) :
    torusMap (p.derivedCoverChoice d π h) (t ^ k : rationalPoints p.torus.toGrp) =
      torusMap (p.derivedCoverChoice d π h) t ^ k :=
  map_pow _ t k

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffineHom C.X.hom] in
theorem torusMap_commute (t₁ t₂ : rationalPoints p.torus.toGrp) :
    Commute (torusMap (p.derivedCoverChoice d π h) t₁)
      (torusMap (p.derivedCoverChoice d π h) t₂) :=
  (Commute.all t₁ t₂).map (torusMap (p.derivedCoverChoice d π h))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem cellPoint_origin : cellPoint q M (cellOrigin q) = 1 := by
  rw [cellPoint_eq]
  simp only [Pi.zero_apply, rootPoint_zero, List.ofFn_const, List.prod_replicate,
    one_pow, torusMap_one, mul_one]

theorem isOpenEmbedding_cellPoint : IsOpenEmbedding (cellPoint q M) := by
  have := isOpenUnits_localField (F := F)
  exact isOpenEmbedding_bigCellPoint q M _ _

theorem map_cellPoint_nhds : map (cellPoint q M) (𝓝 (cellOrigin q)) = 𝓝 1 := by
  rw [(isOpenEmbedding_cellPoint q M).map_nhds_eq, cellPoint_origin]

theorem map_prodMap_cellPoint_left {X : Type*} [TopologicalSpace X] (x₀ : X) :
    map (Prod.map (cellPoint q M) id) (𝓝 (cellOrigin q, x₀)) = 𝓝 ((1 : rationalPoints G), x₀) := by
  rw [show 𝓝 (cellOrigin q, x₀) = 𝓝 (cellOrigin q) ×ˢ 𝓝 x₀ from nhds_prod_eq,
    show 𝓝 ((1 : rationalPoints G), x₀) = 𝓝 (1 : rationalPoints G) ×ˢ 𝓝 x₀ from nhds_prod_eq,
    ← Filter.prod_map_map_eq', map_cellPoint_nhds q M, Filter.map_id]

theorem map_prodMap_cellPoint_right {X : Type*} [TopologicalSpace X] (x₀ : X) :
    map (Prod.map id (cellPoint q M)) (𝓝 (x₀, cellOrigin q)) = 𝓝 (x₀, (1 : rationalPoints G)) := by
  rw [show 𝓝 (x₀, cellOrigin q) = 𝓝 x₀ ×ˢ 𝓝 (cellOrigin q) from nhds_prod_eq,
    show 𝓝 (x₀, (1 : rationalPoints G)) = 𝓝 x₀ ×ˢ 𝓝 (1 : rationalPoints G) from nhds_prod_eq,
    ← Filter.prod_map_map_eq', map_cellPoint_nhds q M, Filter.map_id]

theorem bigCell_mem_nhds : bigCell (q := q) (M := M) ∈ 𝓝 (1 : rationalPoints G) :=
  (isOpenEmbedding_cellPoint q M).isOpen_range.mem_nhds ⟨cellOrigin q, cellPoint_origin q M⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem cellPoint_single_pos (r : Fin (posList q).length) (s : F) :
    cellPoint q M (0, 1, Pi.single r s) = rootPoint q M (posOrder q r) s := by
  rw [cellPoint_eq]
  simp only [Pi.zero_apply, rootPoint_zero, List.ofFn_const, List.prod_replicate, one_pow,
    torusMap_one, one_mul, mul_one]
  rw [List.ofFn_eq_map, List.prod_map_eq_pow_single r _ (fun r' hr' _ => by
      rw [Pi.single_eq_of_ne hr', rootPoint_zero]),
    List.count_finRange, pow_one, Pi.single_eq_same]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem cellPoint_single_neg (r : Fin (negList q).length) (s : F) :
    cellPoint q M (Pi.single r s, 1, 0) = rootPoint q M (negOrder q r) s := by
  rw [cellPoint_eq]
  simp only [Pi.zero_apply, rootPoint_zero, List.ofFn_const, List.prod_replicate, one_pow,
    torusMap_one, mul_one]
  rw [List.ofFn_eq_map, List.prod_map_eq_pow_single r _ (fun r' hr' _ => by
      rw [Pi.single_eq_of_ne hr', rootPoint_zero]),
    List.count_finRange, pow_one, Pi.single_eq_same]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem cellPoint_torus (t : rationalPoints p.torus.toGrp) :
    cellPoint q M (0, t, 0) = torusMap (p.derivedCoverChoice d π h) t := by
  rw [cellPoint_eq]
  simp only [Pi.zero_apply, rootPoint_zero, List.ofFn_const, List.prod_replicate, one_pow,
    one_mul, mul_one]

theorem continuous_rootPoint (α : q.pinning.rootIndex) : Continuous (rootPoint q M α) := by
  have hc := (isOpenEmbedding_cellPoint q M).continuous
  by_cases hα : q.pinning.base.IsPos α
  · obtain ⟨r, hr⟩ := (posOrder q).surjective ⟨α, hα⟩
    have e : rootPoint q M α = fun s => cellPoint q M (0, 1, Pi.single r s) := by
      funext s
      rw [cellPoint_single_pos, hr]
    rw [e]
    exact hc.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_single (A := fun _ => F) r)))
  · obtain ⟨r, hr⟩ := (negOrder q).surjective ⟨α, hα⟩
    have e : rootPoint q M α = fun s => cellPoint q M (Pi.single r s, 1, 0) := by
      funext s
      rw [cellPoint_single_neg, hr]
    rw [e]
    exact hc.comp ((continuous_single (A := fun _ => F) r).prodMk continuous_const)

include q M in
theorem continuous_torusMap :
    Continuous fun t : rationalPoints p.torus.toGrp => torusMap (p.derivedCoverChoice d π h) t := by
  have e : (fun t : rationalPoints p.torus.toGrp => torusMap (p.derivedCoverChoice d π h) t) =
      fun t => cellPoint q M (0, t, 0) := funext fun t => (cellPoint_torus q M t).symm
  rw [e]
  exact (isOpenEmbedding_cellPoint q M).continuous.comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))

open Classical in
/-- The `x_{-i}`-coordinate of the `U⁻`-factor of a point of the cell domain. -/
def negSimpleCoord (i : q.pinning.base.support) (x : CellDomain q) : F :=
  ∑ r, if (negOrder q r : q.pinning.rootIndex) = negIndex q.pinning.rootDatum i then x.1 r else 0

open Classical in
/-- The `x_i`-coordinate of the `U⁺`-factor of a point of the cell domain. -/
def posSimpleCoord (i : q.pinning.base.support) (x : CellDomain q) : F :=
  ∑ r, if (posOrder q r : q.pinning.rootIndex) = i then x.2.2 r else 0

theorem continuous_negSimpleCoord (i : q.pinning.base.support) :
    Continuous (negSimpleCoord q i) := by
  classical
  unfold negSimpleCoord
  refine continuous_finsetSum _ fun r _ => ?_
  by_cases hr : (negOrder q r : q.pinning.rootIndex) = negIndex q.pinning.rootDatum i
  · simp only [hr, ite_true]
    exact (continuous_apply r).comp continuous_fst
  · simp only [hr, ite_false]
    exact continuous_const

theorem continuous_posSimpleCoord (i : q.pinning.base.support) :
    Continuous (posSimpleCoord q i) := by
  classical
  unfold posSimpleCoord
  refine continuous_finsetSum _ fun r _ => ?_
  by_cases hr : (posOrder q r : q.pinning.rootIndex) = i
  · simp only [hr, ite_true]
    exact (continuous_apply r).comp (continuous_snd.comp continuous_snd)
  · simp only [hr, ite_false]
    exact continuous_const

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem negSimpleCoord_origin (i : q.pinning.base.support) :
    negSimpleCoord q i (cellOrigin q) = 0 :=
  Finset.sum_eq_zero fun r _ => by split_ifs <;> rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem posSimpleCoord_origin (i : q.pinning.base.support) :
    posSimpleCoord q i (cellOrigin q) = 0 :=
  Finset.sum_eq_zero fun r _ => by split_ifs <;> rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem simple_mem_posRoots (i : q.pinning.base.support) :
    (i : q.pinning.rootIndex) ∈ posRoots q :=
  RootPairing.Base.isPos_of_mem_support i.2

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem negIndex_mem_negRoots (i : q.pinning.base.support) :
    negIndex q.pinning.rootDatum i ∈ negRoots q := by
  change ¬ q.pinning.base.IsPos (q.pinning.rootDatum.reflectionPerm i i)
  have e2 : q.pinning.base.height (q.pinning.rootDatum.reflectionPerm i i) =
      -q.pinning.base.height (i : q.pinning.rootIndex) :=
    q.pinning.base.height_reflectionPerm_self _
  rw [q.pinning.base.isPos_iff, e2, RootPairing.Base.height_one_of_mem_support i.2]
  omega

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem negProd_mem (x : CellDomain q) :
    (List.ofFn fun r => rootPoint q M (negOrder q r) (x.1 r)).prod ∈
      rootSubgroupPoints q M (negRoots q) :=
  prod_ofFn_rootPoint_mem q M _ (fun r => (negOrder q r).2) x.1

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem posProd_mem (x : CellDomain q) :
    (List.ofFn fun r => rootPoint q M (posOrder q r) (x.2.2 r)).prod ∈
      rootSubgroupPoints q M (posRoots q) :=
  prod_ofFn_rootPoint_mem q M _ (fun r => (posOrder q r).2) x.2.2

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem negProd_mul_mem (i : q.pinning.base.support) (x : CellDomain q) :
    (List.ofFn fun r => rootPoint q M (negOrder q r) (x.1 r)).prod *
        rootPoint q M (negIndex q.pinning.rootDatum i) (-negSimpleCoord q i x) ∈
      rootSubgroupPoints q M (negMinus q i) := by
  classical
  exact prod_ofFn_mul_mem (fun j s => rootPoint q M j s) (fun j s t => rootPoint_add q M j s t) _ _
    (fun s g hg => rootPoint_negSimple_conj_mem_negMinus M i s hg) (fun r => negOrder q r) x.1
    (fun r hr s => rootPoint_mem q M (Ψ := negMinus q i)
      (α := (negOrder q r : q.pinning.rootIndex)) ⟨(negOrder q r).2, hr⟩ s)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem rootPoint_mul_posProd_mem (i : q.pinning.base.support) (x : CellDomain q) :
    rootPoint q M i (-posSimpleCoord q i x) *
        (List.ofFn fun r => rootPoint q M (posOrder q r) (x.2.2 r)).prod ∈
      rootSubgroupPoints q M (posMinus q i) := by
  classical
  have h1 : (List.ofFn fun r => rootPoint q M (posOrder q r) (x.2.2 r)).prod *
      rootPoint q M i (-posSimpleCoord q i x) ∈ rootSubgroupPoints q M (posMinus q i) :=
    prod_ofFn_mul_mem (fun j s => rootPoint q M j s) (fun j s t => rootPoint_add q M j s t) _ _
      (fun s g hg => rootPoint_simple_conj_mem_posMinus M i s hg) (fun r => posOrder q r) x.2.2
      (fun r hr s => rootPoint_mem q M (Ψ := posMinus q i)
        (α := (posOrder q r : q.pinning.rootIndex)) ⟨(posOrder q r).2, hr⟩ s)
  have h2 := rootPoint_simple_conj_mem_posMinus M i (-posSimpleCoord q i x) h1
  rwa [mul_assoc, mul_inv_cancel_right] at h2

end Cell

/-! ### Exact values of the section -/

theorem sMinus_one : sMinus hζ S (q := q) (M := M) 1 = 1 :=
  splitFun_one hζ S _

theorem sPlus_one : sPlus hζ S (q := q) (M := M) 1 = 1 :=
  splitFun_one hζ S _

theorem sectionLift_one : sectionLift hζ S (1 : rationalPoints p.torus.toGrp) = 1 := by
  rw [sectionLift, LocalTorusCover.sectionMap_one, map_one]

/-- On a root subgroup the section is the root lift. -/
theorem sigma_rootPoint (α : q.pinning.rootIndex) (s : F) :
    sigma hζ S (rootPoint q M α s) = rootLift hζ S α s := by
  by_cases hα : q.pinning.base.IsPos α
  · have e : rootPoint q M α s =
        1 * torusMap (p.derivedCoverChoice d π h) (1 : rationalPoints p.torus.toGrp) *
          rootPoint q M α s := by
      rw [torusMap_one, one_mul, one_mul]
    rw [e, (sigma_cell hζ S (one_mem _) 1 (rootPoint_mem q M hα s)).2, sMinus_one,
      sectionLift_one, sPlus_rootPoint hζ S hα, one_mul, one_mul]
  · have e : rootPoint q M α s =
        rootPoint q M α s *
          torusMap (p.derivedCoverChoice d π h) (1 : rationalPoints p.torus.toGrp) * 1 := by
      rw [torusMap_one, mul_one, mul_one]
    rw [e, (sigma_cell hζ S (rootPoint_mem q M hα s) 1 (one_mem _)).2, sPlus_one,
      sectionLift_one, sMinus_rootPoint hζ S hα, mul_one, mul_one]

/-- On the torus the section is the distinguished section. -/
theorem sigma_torusMap (t : rationalPoints p.torus.toGrp) :
    sigma hζ S (torusMap (p.derivedCoverChoice d π h) t) = sectionLift hζ S t := by
  have e : torusMap (p.derivedCoverChoice d π h) t =
      1 * torusMap (p.derivedCoverChoice d π h) t * 1 := by
    rw [one_mul, mul_one]
  rw [e, (sigma_cell hζ S (q := q) (M := M) (one_mem _) t (one_mem _)).2, sMinus_one, sPlus_one,
    one_mul, mul_one]

theorem sigma_one : sigma hζ S (q := q) (M := M) 1 = 1 := by
  have e := sigma_torusMap hζ S (q := q) (M := M) 1
  rwa [torusMap_one, sectionLift_one] at e

/-! ### Good elements -/

/-- An element `x` of the cover is *good* when, near `1`, conjugation by `x` and by its image in
`G(F)` are compatible with the section `σ`. -/
def IsGood (x : Cover hζ S) : Prop :=
  ∀ᶠ g in 𝓝 (1 : rationalPoints G),
    sigma hζ S ((extension hζ S).rightHom x * g * ((extension hζ S).rightHom x)⁻¹) =
      x * sigma hζ S g * x⁻¹

theorem tendsto_conj_one (P : SplitPinning G) (a : rationalPoints G) :
    Tendsto (fun g => a * g * a⁻¹) (𝓝 (1 : rationalPoints G)) (𝓝 1) := by
  have := isTopologicalGroup_points P
  exact ((continuous_const.mul continuous_id).mul continuous_const).tendsto' 1 1
    (by show a * 1 * a⁻¹ = 1; rw [mul_one, mul_inv_cancel])

/-- The good elements form a subgroup. -/
def goodSubgroup : Subgroup (Cover hζ S) where
  carrier := {x | IsGood hζ S x}
  one_mem' := Filter.Eventually.of_forall fun g => by
    simp only [map_one, one_mul, inv_one, mul_one]
  mul_mem' := by
    intro x y hx hy
    have ht := tendsto_conj_one p ((extension hζ S).rightHom y)
    change IsGood hζ S (x * y)
    filter_upwards [hy, ht.eventually hx] with g h1 h2
    rw [map_mul, show (extension hζ S).rightHom x * (extension hζ S).rightHom y * g *
        ((extension hζ S).rightHom x * (extension hζ S).rightHom y)⁻¹ =
      (extension hζ S).rightHom x * ((extension hζ S).rightHom y * g *
        ((extension hζ S).rightHom y)⁻¹) * ((extension hζ S).rightHom x)⁻¹ by group, h2, h1]
    group
  inv_mem' := by
    intro x hx
    have ht := tendsto_conj_one p ((extension hζ S).rightHom x)⁻¹
    change IsGood hζ S x⁻¹
    filter_upwards [ht.eventually hx] with g h1
    rw [show (extension hζ S).rightHom x * (((extension hζ S).rightHom x)⁻¹ * g *
        ((extension hζ S).rightHom x)⁻¹⁻¹) * ((extension hζ S).rightHom x)⁻¹ = g by group]
      at h1
    rw [map_inv, h1]
    group

theorem isGood_iff (x : Cover hζ S) : IsGood hζ S x ↔ x ∈ goodSubgroup hζ S :=
  Iff.rfl

/-- `x̃_i(c)` is good for a simple root `i`: conjugation by `x_i(c)` is the left rank-one exchange
followed by the exact right `U⁺`-equivariance. -/
theorem isGood_rootLift_simple (i : q.pinning.base.support) (c : F) :
    IsGood hζ S (rootLift hζ S i c) := by
  unfold IsGood
  rw [← map_cellPoint_nhds q M, eventually_map]
  have hcont : Tendsto (fun x => 1 + negSimpleCoord q i x * c) (𝓝 (cellOrigin q)) (𝓝 1) :=
    (continuous_const.add ((continuous_negSimpleCoord q i).mul continuous_const)).tendsto' _ _
      (by show 1 + negSimpleCoord q i (cellOrigin q) * c = 1
          rw [negSimpleCoord_origin, zero_mul, add_zero])
  filter_upwards [eventually_eq_pow (natCast_ne_zero hζ) hcont] with x ⟨z, hz⟩
  rw [rightHom_rootLift, ← rootPoint_neg M, ← rootLift_neg, cellPoint_eq]
  obtain ⟨hmem, hσ⟩ := sigma_rootLift_mul hζ S i (negProd_mem q M x) x.2.1 (posProd_mem q M x)
    (negProd_mul_mem q M i x) z hz
  rw [(sigma_mul_right hζ S hmem (rootPoint_mem q M (simple_mem_posRoots q i) (-c))).2, hσ,
    sPlus_rootPoint hζ S (simple_mem_posRoots q i)]

/-- `x̃_{-i}(e)` is good for a simple root `i`: conjugation by `x_{-i}(e)` is the right rank-one
exchange followed by the exact left `U⁻`-equivariance. -/
theorem isGood_rootLift_negSimple (i : q.pinning.base.support) (e : F) :
    IsGood hζ S (rootLift hζ S (negIndex q.pinning.rootDatum i) e) := by
  unfold IsGood
  rw [← map_cellPoint_nhds q M, eventually_map]
  have hcont : Tendsto (fun x => 1 + -e * posSimpleCoord q i x) (𝓝 (cellOrigin q)) (𝓝 1) :=
    (continuous_const.add (continuous_const.mul (continuous_posSimpleCoord q i))).tendsto' _ _
      (by show 1 + -e * posSimpleCoord q i (cellOrigin q) = 1
          rw [posSimpleCoord_origin, mul_zero, add_zero])
  filter_upwards [eventually_eq_pow (natCast_ne_zero hζ) hcont] with x ⟨z, hz⟩
  rw [rightHom_rootLift, ← rootPoint_neg M, ← rootLift_neg, cellPoint_eq]
  obtain ⟨hmem, hσ⟩ := sigma_mul_rootLift hζ S i (negProd_mem q M x) x.2.1 (posProd_mem q M x)
    (rootPoint_mul_posProd_mem q M i x) z hz
  rw [mul_assoc (rootPoint q M (negIndex q.pinning.rootDatum i) e),
    (sigma_mul_left hζ S (rootPoint_mem q M (negIndex_mem_negRoots q i) e) hmem).2, hσ,
    sMinus_rootPoint hζ S (negIndex_mem_negRoots q i)]
  simp only [mul_assoc]

/-- The lift `ñ_i` of the Weyl point is good. -/
theorem isGood_weylLift (i : q.pinning.base.support) : IsGood hζ S (weylLift hζ S i) := by
  have e : weylLift hζ S i = rootLift hζ S i 1 *
      rootLift hζ S (negIndex q.pinning.rootDatum i) (-1) * rootLift hζ S i 1 := by
    simp only [weylLift, FullSteinbergGroup.weylWord, SteinbergPresentationData.weylWord, map_mul]
    simp only [chevalleySteinbergData_opposite, Units.val_one, inv_one]
    rfl
  rw [isGood_iff, e]
  exact mul_mem (mul_mem (isGood_rootLift_simple hζ S i 1) (isGood_rootLift_negSimple hζ S i (-1)))
    (isGood_rootLift_simple hζ S i 1)

/-- Weyl conjugation preserves goodness of root lifts. -/
theorem isGood_rootLift_reflectionPerm {j : q.pinning.rootIndex}
    (hj : ∀ s, IsGood hζ S (rootLift hζ S j s)) (i : q.pinning.base.support) (s : F) :
    IsGood hζ S (rootLift hζ S (q.pinning.rootDatum.reflectionPerm i j) s) := by
  obtain ⟨ε, hε⟩ := exists_conj_rootLift hζ S i j
  have e : rootLift hζ S (q.pinning.rootDatum.reflectionPerm i j) s =
      weylLift hζ S i * rootLift hζ S j (((ε : ℤ) : F) * s) * (weylLift hζ S i)⁻¹ := by
    rw [hε, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one, one_mul]
  rw [e, isGood_iff]
  exact mul_mem (mul_mem (isGood_weylLift hζ S i) (hj _)) (inv_mem (isGood_weylLift hζ S i))

/-- Every root lift is good. -/
theorem isGood_rootLift (α : q.pinning.rootIndex) (s : F) : IsGood hζ S (rootLift hζ S α s) := by
  let P : q.pinning.rootIndex → Prop := fun j => ∀ s, IsGood hζ S (rootLift hζ S j s)
  suffices hP : P α ∧ P (q.pinning.rootDatum.reflectionPerm α α) from hP.1 s
  refine q.pinning.base.induction_reflect (p := fun j => P j ∧
    P (q.pinning.rootDatum.reflectionPerm j j)) α ?_ ?_ ?_
  · rintro j ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rwa [reflectionPerm_self_self]
  · intro i hi
    exact ⟨isGood_rootLift_simple hζ S ⟨i, hi⟩, isGood_rootLift_negSimple hζ S ⟨i, hi⟩⟩
  · rintro j k ⟨h1, h2⟩ hk
    refine ⟨isGood_rootLift_reflectionPerm hζ S h1 ⟨k, hk⟩, ?_⟩
    rw [reflectionPerm_self_reflectionPerm]
    exact isGood_rootLift_reflectionPerm hζ S h2 ⟨k, hk⟩

/-- Every element of the image of the full Steinberg group is good. -/
theorem isGood_steinbergLift (g : FullSteinbergGroup F (chevalleySteinbergData CD .atLeastTwo)) :
    IsGood hζ S (steinbergLift hζ S g) := by
  have hle : (⊤ : Subgroup (FullSteinbergGroup F (chevalleySteinbergData CD .atLeastTwo))) ≤
      (goodSubgroup hζ S).comap (steinbergLift hζ S) := by
    rw [← PresentedGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨⟨α, s⟩, rfl⟩
    exact isGood_rootLift hζ S α s
  exact hle (Subgroup.mem_top g)

/-- An element of the cover over a point of `T(F)` commutes with the distinguished section on
`n`-th powers. -/
theorem conj_sectionLift_of_mem_powerSubgroup (Y : Cover hζ S) (t₁ : rationalPoints p.torus.toGrp)
    (hY : (extension hζ S).rightHom Y = torusMap (p.derivedCoverChoice d π h) t₁)
    {t : rationalPoints p.torus.toGrp} (ht : t ∈ TorusSymbol.powerSubgroup p.torus n) :
    Y * sectionLift hζ S t * Y⁻¹ = sectionLift hζ S t := by
  obtain ⟨s, rfl⟩ := TorusSymbol.mem_powerSubgroup.mp ht
  set c := sectionLift hζ S (s ^ n) * (sectionLift hζ S s ^ n)⁻¹
  have hc : c ∈ Subgroup.center (Cover hζ S) := by
    apply central hζ S
    rw [(extension hζ S).range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, map_pow,
      rightHom_sectionLift, rightHom_sectionLift, torusMap_pow, mul_inv_cancel]
  have hpow : (Y * sectionLift hζ S s * Y⁻¹) ^ n = sectionLift hζ S s ^ n := by
    refine pow_eq_pow_of_rightHom_eq hζ S ?_
    rw [map_mul, map_mul, map_inv, hY, rightHom_sectionLift, (torusMap_commute t₁ s).eq,
      mul_inv_cancel_right]
  have e : sectionLift hζ S (s ^ n) = c * sectionLift hζ S s ^ n := by
    simp only [c, inv_mul_cancel_right]
  rw [e, ← mul_assoc, Subgroup.mem_center_iff.mp hc Y, mul_assoc c, mul_assoc c, ← conj_pow,
    hpow]

/-- An element of the cover over a point of `T(F)` is good. -/
theorem isGood_of_rightHom_eq_torusMap (Y : Cover hζ S) (t₁ : rationalPoints p.torus.toGrp)
    (hY : (extension hζ S).rightHom Y = torusMap (p.derivedCoverChoice d π h) t₁) :
    IsGood hζ S Y := by
  have : IsAffine p.torus.toGrp.X.left := TorusSymbol.isAffine_left p.isSplitTorus
  have hO : IsOpen (TorusSymbol.powerSubgroup p.torus n : Set (rationalPoints p.torus.toGrp)) :=
    LocalTorusCover.isOpen_powerSubgroup hζ p.isSplitTorus
  have hT : ∀ᶠ x in 𝓝 (cellOrigin q), x.2.1 ∈ TorusSymbol.powerSubgroup p.torus n :=
    (continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds
      (hO.mem_nhds (one_mem _))
  unfold IsGood
  rw [← map_cellPoint_nhds q M, eventually_map, hY]
  filter_upwards [hT] with x hx
  set T := torusMap (p.derivedCoverChoice d π h)
  have hV := negProd_mem q M x
  have hU := posProd_mem q M x
  set V := (List.ofFn fun r => rootPoint q M (negOrder q r) (x.1 r)).prod
  set U := (List.ofFn fun r => rootPoint q M (posOrder q r) (x.2.2 r)).prod
  have e2 : T t₁ * (V * T x.2.1 * U) * (T t₁)⁻¹ =
      (T t₁ * V * (T t₁)⁻¹) * T x.2.1 * (T t₁ * U * (T t₁)⁻¹) := by
    calc T t₁ * (V * T x.2.1 * U) * (T t₁)⁻¹
        = (T t₁ * V * (T t₁)⁻¹) * (T t₁ * T x.2.1 * (T t₁)⁻¹) * (T t₁ * U * (T t₁)⁻¹) := by
          group
      _ = _ := by rw [(torusMap_commute t₁ x.2.1).eq, mul_inv_cancel_right]
  rw [cellPoint_eq, e2,
    (sigma_cell hζ S (torusMap_conj_mem hζ S _ t₁ hV) x.2.1 (torusMap_conj_mem hζ S _ t₁ hU)).2,
    (sigma_cell hζ S hV x.2.1 hU).2, sMinus_torus_conj hζ S Y t₁ hY hV,
    sPlus_torus_conj hζ S Y t₁ hY hU]
  have hcomm := conj_sectionLift_of_mem_powerSubgroup hζ S Y t₁ hY hx
  have hcomm' : Y⁻¹ * sectionLift hζ S x.2.1 * Y = sectionLift hζ S x.2.1 := by
    calc Y⁻¹ * sectionLift hζ S x.2.1 * Y
        = Y⁻¹ * (Y * sectionLift hζ S x.2.1 * Y⁻¹) * Y := by rw [hcomm]
      _ = sectionLift hζ S x.2.1 := by group
  calc Y * sMinus hζ S V * Y⁻¹ * sectionLift hζ S x.2.1 * (Y * sPlus hζ S U * Y⁻¹)
      = Y * sMinus hζ S V * (Y⁻¹ * sectionLift hζ S x.2.1 * Y) * sPlus hζ S U * Y⁻¹ := by group
    _ = _ := by rw [hcomm']; group

/-- **Every element of the cover is good.** The cover is generated by the image of the full
Steinberg group and the image of the torus cover. -/
theorem isGood (x : Cover hζ S) : IsGood hζ S x := by
  obtain ⟨g, y, rfl⟩ := SplitK2CoverPushout.exists_eq_steinbergLift_mul_torusLift S _ x
  rw [isGood_iff]
  exact mul_mem (isGood_steinbergLift hζ S g) (isGood_of_rightHom_eq_torusMap hζ S _ _
    (SplitK2CoverPushout.rightHom_torusLift S _ y))

/-! ### Left compatibility with root lifts -/

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem prod_ofFn_rootPoint_zero {m : ℕ} (f : Fin m → q.pinning.rootIndex) :
    (List.ofFn fun r => rootPoint q M (f r) ((0 : Fin m → F) r)).prod = 1 := by
  simp only [Pi.zero_apply, rootPoint_zero, List.ofFn_const, List.prod_replicate, one_pow]

variable (q M) in
/-- Ordered products of root points depend continuously on their parameters. -/
theorem continuous_prod_ofFn {X : Type*} [TopologicalSpace X] {m : ℕ}
    (f : Fin m → q.pinning.rootIndex) {a : X → Fin m → F} (ha : Continuous a) :
    Continuous fun x => (List.ofFn fun r => rootPoint q M (f r) (a x r)).prod := by
  have := isTopologicalGroup_points p
  simp only [List.ofFn_eq_map]
  exact continuous_list_prod _ fun r _ =>
    (continuous_rootPoint q M (f r)).comp ((continuous_apply r).comp ha)

/-- A root `α` is *left compatible* when `σ(x_α(c) g) = x̃_α(c) σ(g)` for `(c, g)` near
`(0, 1)`. -/
def IsLeftCompatible (α : q.pinning.rootIndex) : Prop :=
  ∀ᶠ cg in 𝓝 ((0 : F), (1 : rationalPoints G)),
    sigma hζ S (rootPoint q M α cg.1 * cg.2) = rootLift hζ S α cg.1 * sigma hζ S cg.2

variable (q M) in
theorem eventually_snd_mem_bigCell {X : Type*} [TopologicalSpace X] (x₀ : X) :
    ∀ᶠ xg : X × rationalPoints G in 𝓝 (x₀, 1), xg.2 ∈ bigCell (q := q) (M := M) :=
  (continuous_snd.tendsto (x₀, (1 : rationalPoints G))).eventually (bigCell_mem_nhds q M)

/-- Negative roots are left compatible, exactly, by left `U⁻`-equivariance of `σ`. -/
theorem isLeftCompatible_of_not_isPos {α : q.pinning.rootIndex}
    (hα : ¬ q.pinning.base.IsPos α) : IsLeftCompatible hζ S α := by
  filter_upwards [eventually_snd_mem_bigCell q M (0 : F)] with cg hg
  rw [(sigma_mul_left hζ S (rootPoint_mem q M hα cg.1) hg).2, sMinus_rootPoint hζ S hα]

/-- Simple roots are left compatible, by the left rank-one exchange on the big cell. -/
theorem isLeftCompatible_simple (i : q.pinning.base.support) :
    IsLeftCompatible hζ S (i : q.pinning.rootIndex) := by
  unfold IsLeftCompatible
  rw [← map_prodMap_cellPoint_right q M (0 : F), eventually_map]
  have hcont : Tendsto (fun cx : F × CellDomain q => 1 + negSimpleCoord q i cx.2 * cx.1)
      (𝓝 ((0 : F), cellOrigin q)) (𝓝 1) :=
    (continuous_const.add (((continuous_negSimpleCoord q i).comp continuous_snd).mul
      continuous_fst)).tendsto' _ _
      (by show 1 + negSimpleCoord q i (cellOrigin q) * 0 = 1; rw [mul_zero, add_zero])
  filter_upwards [eventually_eq_pow (natCast_ne_zero hζ) hcont] with cx ⟨z, hz⟩
  change sigma hζ S (rootPoint q M i cx.1 * cellPoint q M cx.2) =
    rootLift hζ S i cx.1 * sigma hζ S (cellPoint q M cx.2)
  rw [cellPoint_eq]
  exact (sigma_rootLift_mul hζ S i (negProd_mem q M cx.2) cx.2.2.1 (posProd_mem q M cx.2)
    (negProd_mul_mem q M i cx.2) z hz).2

/-- Weyl conjugation preserves left compatibility: conjugate by the good element `ñ_i`. -/
theorem isLeftCompatible_reflectionPerm {j : q.pinning.rootIndex}
    (hj : IsLeftCompatible hζ S j) (i : q.pinning.base.support) :
    IsLeftCompatible hζ S (q.pinning.rootDatum.reflectionPerm i j) := by
  have := isTopologicalGroup_points p
  obtain ⟨ε, hε⟩ := exists_conj_rootLift hζ S i j
  set w := weylLift hζ S i
  set nG := (extension hζ S).rightHom w
  set e : F := ((ε : ℤ) : F)
  have hee : ∀ c : F, e * (e * c) = c := fun c => by
    rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one, one_mul]
  have hεG : ∀ s, nG * rootPoint q M j s * nG⁻¹ =
      rootPoint q M (q.pinning.rootDatum.reflectionPerm i j) (e * s) := fun s => by
    have h0 := congrArg (extension hζ S).rightHom (hε s)
    rwa [map_mul, map_mul, map_inv, rightHom_rootLift, rightHom_rootLift] at h0
  have hφ : Tendsto (fun cg : F × rationalPoints G => (e * cg.1, nG⁻¹ * cg.2 * nG))
      (𝓝 ((0 : F), (1 : rationalPoints G))) (𝓝 ((0 : F), (1 : rationalPoints G))) :=
    ((continuous_const.mul continuous_fst).prodMk
      ((continuous_const.mul continuous_snd).mul continuous_const)).tendsto' _ _
      (by show (e * 0, nG⁻¹ * 1 * nG) = ((0 : F), (1 : rationalPoints G))
          rw [mul_zero, mul_one, inv_mul_cancel])
  have hψ : Tendsto (fun cg : F × rationalPoints G =>
      rootPoint q M j (e * cg.1) * (nG⁻¹ * cg.2 * nG))
      (𝓝 ((0 : F), (1 : rationalPoints G))) (𝓝 1) :=
    (((continuous_rootPoint q M j).comp (continuous_const.mul continuous_fst)).mul
      ((continuous_const.mul continuous_snd).mul continuous_const)).tendsto' _ _
      (by show rootPoint q M j (e * 0) * (nG⁻¹ * 1 * nG) = 1
          rw [mul_zero, rootPoint_zero, mul_one, inv_mul_cancel, one_mul])
  have hg : Tendsto (fun cg : F × rationalPoints G => cg.2)
      (𝓝 ((0 : F), (1 : rationalPoints G))) (𝓝 1) :=
    continuous_snd.tendsto ((0 : F), (1 : rationalPoints G))
  filter_upwards [hφ.eventually hj, hψ.eventually (isGood hζ S w),
    hg.eventually (isGood hζ S w⁻¹)] with cg h1 h2 h3
  rw [map_inv, inv_inv] at h3
  have e0 : rootPoint q M (q.pinning.rootDatum.reflectionPerm i j) cg.1 * cg.2 =
      nG * (rootPoint q M j (e * cg.1) * (nG⁻¹ * cg.2 * nG)) * nG⁻¹ := by
    rw [← hee cg.1, ← hεG, hee]
    group
  have e1 : rootLift hζ S (q.pinning.rootDatum.reflectionPerm i j) cg.1 =
      w * rootLift hζ S j (e * cg.1) * w⁻¹ := by
    rw [hε, hee]
  rw [e0, h2, h1, h3, e1]
  group

/-- **Every root is left compatible.** -/
theorem isLeftCompatible (α : q.pinning.rootIndex) : IsLeftCompatible hζ S α := by
  suffices hP : IsLeftCompatible hζ S α ∧
      IsLeftCompatible hζ S (q.pinning.rootDatum.reflectionPerm α α) from hP.1
  refine q.pinning.base.induction_reflect (p := fun j => IsLeftCompatible hζ S j ∧
    IsLeftCompatible hζ S (q.pinning.rootDatum.reflectionPerm j j)) α ?_ ?_ ?_
  · rintro j ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rw [reflectionPerm_self_self]
    exact h1
  · intro i hi
    exact ⟨isLeftCompatible_simple hζ S ⟨i, hi⟩,
      isLeftCompatible_of_not_isPos hζ S (negIndex_mem_negRoots q ⟨i, hi⟩)⟩
  · rintro j k ⟨h1, h2⟩ hk
    refine ⟨isLeftCompatible_reflectionPerm hζ S h1 ⟨k, hk⟩, ?_⟩
    rw [reflectionPerm_self_reflectionPerm]
    exact isLeftCompatible_reflectionPerm hζ S h2 ⟨k, hk⟩

/-- **Left compatibility with ordered products of root points**, for parameters near `0` and
`g` near `1`. -/
theorem eventually_sigma_prod_mul {m : ℕ} (f : Fin m → q.pinning.rootIndex) :
    ∀ᶠ bg in 𝓝 ((0 : Fin m → F), (1 : rationalPoints G)),
      sigma hζ S ((List.ofFn fun r => rootPoint q M (f r) (bg.1 r)).prod * bg.2) =
        (List.ofFn fun r => rootLift hζ S (f r) (bg.1 r)).prod * sigma hζ S bg.2 := by
  induction m with
  | zero => exact Filter.Eventually.of_forall fun bg => by simp
  | succ m ih =>
    have := isTopologicalGroup_points p
    have hT : Tendsto (fun bg : (Fin (m + 1) → F) × rationalPoints G =>
        ((fun r : Fin m => bg.1 r.succ), bg.2))
        (𝓝 ((0 : Fin (m + 1) → F), (1 : rationalPoints G)))
        (𝓝 ((0 : Fin m → F), (1 : rationalPoints G))) :=
      ((continuous_pi fun r => (continuous_apply r.succ).comp continuous_fst).prodMk
        continuous_snd).tendsto' _ _ rfl
    have hP : Tendsto (fun bg : (Fin (m + 1) → F) × rationalPoints G =>
        (bg.1 0, (List.ofFn fun r : Fin m => rootPoint q M (f r.succ) (bg.1 r.succ)).prod * bg.2))
        (𝓝 ((0 : Fin (m + 1) → F), (1 : rationalPoints G)))
        (𝓝 ((0 : F), (1 : rationalPoints G))) := by
      refine (((continuous_apply 0).comp continuous_fst).prodMk
        ((continuous_prod_ofFn q M (fun r : Fin m => f r.succ)
          (a := fun bg : (Fin (m + 1) → F) × rationalPoints G => fun r : Fin m => bg.1 r.succ)
          (continuous_pi fun r => (continuous_apply r.succ).comp continuous_fst)).mul
            continuous_snd)).tendsto' _ _ ?_
      show ((0 : Fin (m + 1) → F) 0,
        (List.ofFn fun r : Fin m => rootPoint q M (f r.succ) ((0 : Fin (m + 1) → F) r.succ)).prod *
          1) = ((0 : F), (1 : rationalPoints G))
      simp only [Pi.zero_apply, rootPoint_zero, List.ofFn_const, List.prod_replicate, one_pow,
        mul_one]
    filter_upwards [hT.eventually (ih (fun r => f r.succ)),
      hP.eventually (isLeftCompatible hζ S (f 0))] with bg h1 h2
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons,
      mul_assoc (rootPoint q M (f 0) (bg.1 0)), h2, h1,
      mul_assoc (rootLift hζ S (f 0) (bg.1 0))]

/-! ### Local multiplicativity -/

/-- **The section `σ` is multiplicative near `(1, 1)`.** -/
theorem eventually_sigma_mul :
    ∀ᶠ gh in 𝓝 ((1 : rationalPoints G), (1 : rationalPoints G)),
      sigma hζ S (q := q) (M := M) (gh.1 * gh.2) =
        sigma hζ S gh.1 * sigma hζ S gh.2 := by
  have := isTopologicalGroup_points p
  have : IsAffine p.torus.toGrp.X.left := TorusSymbol.isAffine_left p.isSplitTorus
  rw [← map_prodMap_cellPoint_left q M (1 : rationalPoints G), eventually_map]
  have hO : IsOpen (TorusSymbol.powerSubgroup p.torus n : Set (rationalPoints p.torus.toGrp)) :=
    LocalTorusCover.isOpen_powerSubgroup hζ p.isSplitTorus
  have hT : ∀ᶠ xg in 𝓝 (cellOrigin q, (1 : rationalPoints G)),
      xg.1.2.1 ∈ TorusSymbol.powerSubgroup p.torus n :=
    ((continuous_fst.comp continuous_snd).comp continuous_fst).continuousAt.preimage_mem_nhds
      (hO.mem_nhds (one_mem _))
  have hU : Tendsto (fun xg : CellDomain q × rationalPoints G =>
      (List.ofFn fun r => rootPoint q M (posOrder q r) (xg.1.2.2 r)).prod * xg.2)
      (𝓝 (cellOrigin q, (1 : rationalPoints G))) (𝓝 1) :=
    ((continuous_prod_ofFn q M (fun r => (posOrder q r : q.pinning.rootIndex))
      (continuous_snd.comp (continuous_snd.comp continuous_fst))).mul
        continuous_snd).tendsto' _ _
      (by show (List.ofFn fun r => rootPoint q M (posOrder q r)
              ((0 : Fin (posList q).length → F) r)).prod * 1 = 1
          rw [prod_ofFn_rootPoint_zero, mul_one])
  have hB : Tendsto (fun xg : CellDomain q × rationalPoints G => (xg.1.2.2, xg.2))
      (𝓝 (cellOrigin q, (1 : rationalPoints G)))
      (𝓝 ((0 : Fin (posList q).length → F), (1 : rationalPoints G))) :=
    ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk
      continuous_snd).tendsto' _ _ rfl
  filter_upwards [hT, hU.eventually (bigCell_mem_nhds q M),
    hB.eventually (eventually_sigma_prod_mul hζ S (fun r => (posOrder q r : q.pinning.rootIndex)))]
    with xg ht hΩ hL
  change sigma hζ S (cellPoint q M xg.1 * xg.2) =
    sigma hζ S (cellPoint q M xg.1) * sigma hζ S xg.2
  rw [cellPoint_eq, (sigma_cell hζ S (negProd_mem q M xg.1) xg.1.2.1 (posProd_mem q M xg.1)).2]
  have e : (List.ofFn fun r => rootPoint q M (negOrder q r) (xg.1.1 r)).prod *
        torusMap (p.derivedCoverChoice d π h) xg.1.2.1 *
        (List.ofFn fun r => rootPoint q M (posOrder q r) (xg.1.2.2 r)).prod * xg.2 =
      (List.ofFn fun r => rootPoint q M (negOrder q r) (xg.1.1 r)).prod *
        (torusMap (p.derivedCoverChoice d π h) xg.1.2.1 *
          ((List.ofFn fun r => rootPoint q M (posOrder q r) (xg.1.2.2 r)).prod * xg.2)) := by
    simp only [mul_assoc]
  rw [e, (sigma_mul_left hζ S (negProd_mem q M xg.1) (sigma_torus_mul hζ S ht hΩ).1).2,
    (sigma_torus_mul hζ S ht hΩ).2, hL,
    sPlus_prod_ofFn hζ S _ (fun r => (posOrder q r).2)]
  simp only [mul_assoc]

end Langlands.Covering.BrylinskiDeligne.LocalSplitCover
