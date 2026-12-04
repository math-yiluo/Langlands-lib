import Langlands.Geometry.Building.KPConcaveRayExchange
import Langlands.Geometry.Building.OppositeRootExchangeInCell
import Langlands.Geometry.Building.LocalRootProductInjectivity
import Langlands.Geometry.Building.PointParahoricRootIntersection

/-! # Opposite rays of depth zero inside an ordered open cell

Let `g` vanish at `0`, at `±c` for a root `c`, and at `±2c` when these are roots, and let
`0 ≤ d ≤ g` on the roots with `d 0 = 0`. A product `p q` with `p` in the block of `-c` and `q` in
the block of `c` at
depth `g` that is an ordered cell product of blocks at depth `d`, for a generic cocharacter
negative on `c`, is a product of elements of the block of `c`, the torus term at depth `g(0)`
and the block of `-c`. The rank-one calculation in the generic open cell gives the three
factors in the actual root groups and the centralizer. Uniqueness of open cell coordinates and
of ordered root coordinates identifies them with the cell coordinates at depth `d`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal Pointwise

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building.MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))} [IsAffineHom G.X.hom]
  (B : BuildingData F G)

private theorem prod_ofFn_eq_single_of {M : Type*} [Monoid M] {n : ℕ}
    (f : Fin n → M) (r : Fin n) (hf : ∀ j, j ≠ r → f j = 1) :
    (List.ofFn f).prod = f r := by
  classical
  rw [List.ofFn_eq_map, List.prod_map_eq_pow_single r f (fun j hj _ => hf j hj)]
  simp

/-- For a real function `g`, the block of `ord ∘ g` at a root is the real-depth block
`U_{a,x,g(a)} U_{2a,x,g(2a)}`. -/
theorem coe_depthRootBlock_ord (x : B.Apartment) (g : characterLattice B.S → ℝ)
    {a : characterLattice B.S} (ha : a ∈ relativeRoots B.i) :
    (B.depthRootBlock x (fun b => DepthIndex.ord (g b)) a : Set (rationalPoints G)) =
      B.apartment.filtrationBlock x g a := by
  classical
  have hD : B.depthDoubleFiltration x (fun b => DepthIndex.ord (g b)) a =
      B.apartment.doubleFiltration x a (g (2 • a)) := by
    by_cases h2a : 2 • a ∈ relativeRoots B.i
    · rw [depthDoubleFiltration, ite_eq_left h2a, KPApartmentData.depthFiltration_ord,
        B.apartment.doubleFiltration_of_mem x a _ h2a]
    · rw [depthDoubleFiltration, ite_eq_right h2a,
        B.apartment.doubleFiltration_of_not_mem x a _ h2a]
  rw [B.coe_depthRootBlock_eq_mul x _ ha, hD]
  change (B.apartment.depthFiltration x a (DepthIndex.ord (g a)) : Set (rationalPoints G)) *
    (B.apartment.doubleFiltration x a (g (2 • a)) : Set (rationalPoints G)) = _
  rw [KPApartmentData.depthFiltration_ord]
  rfl

/-- **Isolation of one ordered root coordinate.** Let `a` enumerate without repetition the
indivisible roots positive on `mu` and let `w j` lie in the block of `a j` at depth `d`. If the
ordered product of the `w j` lies in the root group of a root `e` positive on `mu`, then for the
index `r` with `e = a r` or `e = 2 a r` the product equals `w r`. -/
theorem exists_eq_orderedBlock_coordinate (x : B.Apartment) (d : characterLattice B.S → ℝ)
    (mu : cocharacterLattice B.S) {n : ℕ} (a : Fin n → relativeRoots B.i)
    (hai : Function.Injective a)
    (ha : Set.range (fun j => (a j : characterLattice B.S)) =
      RelativeRoot.indivisiblePositiveRoots B.i mu)
    (w : Fin n → rationalPoints G) (hw : ∀ j, w j ∈ B.apartment.filtrationBlock x d (a j))
    {e : characterLattice B.S} (he : e ∈ positiveRelativeRoots B.i mu)
    (hy : (List.ofFn w).prod ∈ B.rootGroup e) :
    ∃ r, ((e = a r) ∨ e = 2 • (a r : characterLattice B.S)) ∧ (List.ofFn w).prod = w r := by
  classical
  have : Smooth G.X.hom := B.isConnectedReductive.smooth
  have hS : IsSplitTorus B.S.toGrp := B.isMaximalSplitTorus.isSplitSubtorus.1
  obtain ⟨b, hb, heb⟩ :=
    RelativeRoot.HasOppositeFactorPairs.exists_indivisiblePositiveRoot_eq_or_double
      B.i hS B.hasOppositeFactorPairs mu he
  obtain ⟨r, hr⟩ := (show b ∈ Set.range (fun j => (a j : characterLattice B.S)) by
    rw [ha]; exact hb)
  have hr' : (a r : characterLattice B.S) = b := hr
  have hyr : (List.ofFn w).prod ∈ B.rootGroup (a r) := by
    rw [hr']
    rcases heb with rfl | rfl
    · exact hy
    · exact RelativeRoot.double_subgroup_le B.i b (Over.mk (𝟙 _)) hy
  have hinja : Function.Injective (fun j => (a j : characterLattice B.S)) :=
    fun j l h => hai (Subtype.ext h)
  let t : ∀ j, (RelativeRoot.subgroup B.i (a j : characterLattice B.S)).carrier
      (Over.mk (𝟙 _)) := fun j =>
    ⟨w j, B.apartment.filtrationBlock_subset_rootGroupPoints x d _ (hw j)⟩
  let s : ∀ j, (RelativeRoot.subgroup B.i (a j : characterLattice B.S)).carrier
      (Over.mk (𝟙 _)) := fun j =>
    if h : j = r then ⟨(List.ofFn w).prod, by rw [h]; exact hyr⟩ else 1
  have hsprod : (List.ofFn fun j => (s j : rationalPoints G)).prod = (List.ofFn w).prod := by
    rw [prod_ofFn_eq_single_of (fun j => (s j : rationalPoints G)) r
      (fun j hj => by simp only [s, dite_eq_right hj, OneMemClass.coe_one])]
    simp only [s, dite_eq_left rfl]
  have hts : t = s :=
    RelativeRoot.orderedRootSubgroupPoints_injective_of_hasOppositeFactorPairs B.i hS
      B.hasOppositeFactorPairs mu (fun j => (a j : characterLattice B.S)) hinja ha
      (Over.mk (𝟙 _)) (hsprod.symm : (List.ofFn fun j => (t j : rationalPoints G)).prod = _)
  have hcoord := congrArg (fun z => (z r : rationalPoints G)) hts
  simp only [t, s, dite_eq_left rfl] at hcoord
  refine ⟨r, ?_, hcoord.symm⟩
  rcases heb with rfl | rfl
  · exact Or.inl hr'.symm
  · exact Or.inr (by rw [hr'])

/-- **A coordinate on a ray of depth zero.** Let `g` vanish at a root `e` and at `2e` when this
is a root, and let `0 ≤ d ≤ g` on the roots. An element of the root group of `e` lying in the
block of `b` at depth `d`, where `e = b` or `e = 2b`, lies in the block of `e` at depth `g`. For
`e = 2b` the ordinary factor lies in the doubled root group, so it has depth `2 d(b) ≥ 0` there
by V4. -/
theorem mem_depthRootBlock_of_mem_filtrationBlock_of_zero (x : B.Apartment)
    (d g : characterLattice B.S → ℝ)
    (hd : ∀ a ∈ relativeRoots B.i, 0 ≤ d a) (hdg : ∀ a ∈ relativeRoots B.i, d a ≤ g a)
    {e : characterLattice B.S} (he : e ∈ relativeRoots B.i) (hge : g e = 0)
    (hg2e : 2 • e ∈ relativeRoots B.i → g (2 • e) = 0)
    {b : characterLattice B.S} (hb : b ∈ relativeRoots B.i) (heb : e = b ∨ e = 2 • b)
    {y : rationalPoints G} (hy : y ∈ B.rootGroup e)
    (hyb : y ∈ B.apartment.filtrationBlock x d b) :
    y ∈ B.depthRootBlock x (fun b => DepthIndex.ord (g b)) e := by
  have hzero {a : characterLattice B.S} (ha : a ∈ relativeRoots B.i) (hga : g a = 0) :
      d a = g a :=
    le_antisymm (hdg a ha) (hga ▸ hd a ha)
  change y ∈ (B.depthRootBlock x (fun b => DepthIndex.ord (g b)) e : Set (rationalPoints G))
  rw [B.coe_depthRootBlock_ord x g he]
  rcases heb with heb | heb
  · rw [← heb] at hyb
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hyb
    refine ⟨y₁, by rwa [← hzero he hge], y₂, ?_, rfl⟩
    by_cases h2 : 2 • e ∈ relativeRoots B.i
    · rwa [← hzero h2 (hg2e h2)]
    · rw [B.apartment.doubleFiltration_of_not_mem x e _ h2] at hy₂ ⊢
      exact hy₂
  · subst heb
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hyb
    rw [B.apartment.doubleFiltration_of_mem x b _ he, hzero he hge, hge] at hy₂
    have hy₂G : y₂ ∈ B.rootGroup (2 • b) := hy₂.1
    have hy₁G : y₁ ∈ B.rootGroup (2 • b) := by
      have h := Subgroup.mul_mem _ hy (Subgroup.inv_mem _ hy₂G)
      rwa [mul_inv_cancel_right] at h
    have hy₁0 : y₁ ∈ B.apartment.filtration x b 0 :=
      B.apartment.filtration_antitone x b (hd b hb) hy₁
    have hy₁2 : y₁ ∈ B.apartment.filtration x (2 • b) 0 :=
      B.apartment.mem_filtration_double_of_mem_filtration x hb he hy₁G hy₁0
    refine ⟨y₁ * y₂, ?_, 1, Subgroup.one_mem _, mul_one _⟩
    rw [hge]
    exact Subgroup.mul_mem _ hy₁2 hy₂

variable (hT : IsTorus B.centralizer.Z)

set_option maxHeartbeats 1600000 in
/-- **Opposite rays of depth zero in an ordered open cell.** Let `c` be a root, `g` real with
`g(c) = g(-c) = g(0) = 0` and `g(±2c) = 0` when `±2c` are roots, and `0 ≤ d ≤ g` on the roots
with `d(0) = 0`. Let `p` lie in the block of `-c` and `q` in the block of `c` at depth `g`. If
`p q` is an ordered product of blocks at depth `d` over the indivisible roots positive on `-μ`,
the torus term at depth `d(0)` and blocks over the indivisible roots positive on `μ`, where
`⟨c, μ⟩ < 0`, then `p q` lies in the block of `c` times the torus term at depth `g(0)` times the
block of `-c`, all at depth `g`. -/
theorem mul_mem_of_eq_orderedProduct_of_zero_ray (x : B.Apartment)
    (d g : characterLattice B.S → ℝ)
    (hd : ∀ a ∈ relativeRoots B.i, 0 ≤ d a) (hdg : ∀ a ∈ relativeRoots B.i, d a ≤ g a)
    (hd0 : d 0 = 0) (hg0 : g 0 = 0)
    {c : characterLattice B.S} (hc : c ∈ relativeRoots B.i) (hgc : g c = 0) (hgnc : g (-c) = 0)
    (hg2c : 2 • c ∈ relativeRoots B.i → g (2 • c) = 0)
    (hg2nc : 2 • (-c) ∈ relativeRoots B.i → g (2 • (-c)) = 0)
    (mu : cocharacterLattice B.S) (hcmu : latticePairing B.S c mu < 0)
    {nneg npos : ℕ} (aneg : Fin nneg → relativeRoots B.i) (apos : Fin npos → relativeRoots B.i)
    (hanegi : Function.Injective aneg)
    (haneg : Set.range (fun j => (aneg j : characterLattice B.S)) =
      RelativeRoot.indivisiblePositiveRoots B.i (-mu))
    (haposi : Function.Injective apos)
    (hapos : Set.range (fun j => (apos j : characterLattice B.S)) =
      RelativeRoot.indivisiblePositiveRoots B.i mu)
    {p q : rationalPoints G}
    (hp : p ∈ B.depthRootBlock x (fun b => DepthIndex.ord (g b)) (-c))
    (hq : q ∈ B.depthRootBlock x (fun b => DepthIndex.ord (g b)) c)
    (u : Fin nneg → rationalPoints G) (t : rationalPoints G) (v : Fin npos → rationalPoints G)
    (hu : ∀ j, u j ∈ B.apartment.filtrationBlock x d (aneg j))
    (ht : t ∈ (B.depthTorusFiltration hT (DepthIndex.ord (d 0))).map
      (rationalPoints.map B.centralizer.j))
    (hv : ∀ k, v k ∈ B.apartment.filtrationBlock x d (apos k))
    (heq : p * q = (List.ofFn u).prod * t * (List.ofFn v).prod) :
    p * q ∈ (B.depthRootBlock x (fun b => DepthIndex.ord (g b)) c : Set (rationalPoints G)) *
      B.depthTorusImage hT (DepthIndex.ord (g 0)) *
        B.depthRootBlock x (fun b => DepthIndex.ord (g b)) (-c) := by
  classical
  have : Smooth G.X.hom := B.isConnectedReductive.smooth
  have hS : IsSplitTorus B.S.toGrp := B.isMaximalSplitTorus.isSplitSubtorus.1
  have hspan := relativeRootsRestrictedCharactersSpan (UnramifiedClosure F) G
    B.isConnectedReductive B.S B.i B.isMaximalSplitTorus
  have hnc : -c ∈ relativeRoots B.i :=
    B.neg_mem_relativeRoots_of_hasOppositeFactorPairs B.hasOppositeFactorPairs ⟨c, hc⟩
  have hblock_le (e : characterLattice B.S) :
      B.depthRootBlock x (fun b => DepthIndex.ord (g b)) e ≤ B.rootGroup e := by
    unfold depthRootBlock
    refine sup_le (B.apartment.depthFiltration_le_rootGroupPoints x e _) ?_
    by_cases h2 : 2 • e ∈ relativeRoots B.i
    · rw [depthDoubleFiltration, ite_eq_left h2]
      exact fun y hy => RelativeRoot.double_subgroup_le B.i e (Over.mk (𝟙 _))
        (B.apartment.depthFiltration_le_rootGroupPoints x _ _ hy)
    · rw [depthDoubleFiltration, ite_eq_right h2]
      exact bot_le
  have hspanmem {Ψ : Set (characterLattice B.S)} {e : characterLattice B.S} (he : e ∈ Ψ)
      {y : rationalPoints G} (hy : y ∈ B.rootGroup e) : y ∈ B.rootGroupSpan Ψ := by
    unfold rootGroupSpan
    exact (le_iSup₂ (f := fun b (_ : b ∈ Ψ) => B.rootGroup b) e he) hy
  have hcpos : c ∈ positiveRelativeRoots B.i (-mu) :=
    ⟨hc, by rw [map_neg]; exact neg_pos.mpr hcmu⟩
  have hncpos : -c ∈ positiveRelativeRoots B.i mu :=
    ⟨hnc, by rw [map_neg, LinearMap.neg_apply]; exact neg_pos.mpr hcmu⟩
  have hprodSpan {n : ℕ} (a : Fin n → relativeRoots B.i) (nu : cocharacterLattice B.S)
      (ha : Set.range (fun j => (a j : characterLattice B.S)) =
        RelativeRoot.indivisiblePositiveRoots B.i nu)
      (w : Fin n → rationalPoints G) (hw : ∀ j, w j ∈ B.apartment.filtrationBlock x d (a j)) :
      (List.ofFn w).prod ∈ B.rootGroupSpan (positiveRelativeRoots B.i nu) := by
    refine Subgroup.list_prod_mem _ fun y hy => ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    have hj : (a j : characterLattice B.S) ∈ RelativeRoot.indivisiblePositiveRoots B.i nu :=
      ha ▸ Set.mem_range_self j
    exact hspanmem
      (show (a j : characterLattice B.S) ∈ positiveRelativeRoots B.i nu from ⟨(a j).2, hj.2⟩)
      (B.apartment.filtrationBlock_subset_rootGroupPoints x d _ (hw j))
  obtain ⟨t₀, ht₀, rfl⟩ := Subgroup.mem_map.mp ht
  have hU := hprodSpan aneg (-mu) haneg u hu
  have hV := hprodSpan apos mu hapos v hv
  have hcell : p * q ∈
      (RationalPoint.unipotent (Dynamic.oppositeCocharacter (CommGroupScheme.groupHom mu ≫ B.i)) :
        Set (rationalPoints G)) * centralizerPoints B.i *
        RationalPoint.unipotent (CommGroupScheme.groupHom mu ≫ B.i) := by
    rw [heq]
    refine Set.mul_mem_mul (Set.mul_mem_mul ?_
      (map_mem_centralizerPoints B.centralizer.isRepresentedBy t₀)) ?_
    · rw [← groupHom_neg_comp_eq_oppositeCocharacter]
      exact B.rootGroupSpan_le_dynamicUnipotent (-mu) (fun _ hb => hb.2) hU
    · exact B.rootGroupSpan_le_dynamicUnipotent mu (fun _ hb => hb.2) hV
  have hnmu : 0 < latticePairing B.S (-c) mu := by
    rw [map_neg, LinearMap.neg_apply]
    exact neg_pos.mpr hcmu
  have hqG : q ∈ rootGroupPoints B.i (-(-c)) := by
    rw [neg_neg]
    exact hblock_le c hq
  obtain ⟨_, ⟨q', hq', w, hw, rfl⟩, p', hp', hpq⟩ :=
    exists_opposite_root_factors_of_mem_oppositeCell hS (hS.finite_relativeRoots B.i) hspan
      B.hasOppositeFactorPairs mu hnc (by rwa [neg_neg]) hnmu (hblock_le (-c) hp) hqG hcell
  rw [neg_neg] at hq'
  have hpq : q' * w * p' = p * q := hpq
  let T : Over (Spec (CommRingCat.of (UnramifiedClosure F))) := Over.mk (𝟙 _)
  have hw' : w ∈ (torusCentralizer B.i).carrier T := by rwa [torusCentralizer_carrier_base]
  let z := (B.centralizer.isRepresentedBy.pointsEquiv T).symm ⟨w, hw'⟩
  have hz : rationalPoints.map B.centralizer.j z = w :=
    SubgroupFunctor.IsRepresentedBy.pointsEquiv_symm_comp B.centralizer.isRepresentedBy _
  obtain ⟨hqu, hzt, hpv⟩ := B.eq_of_mul_eq_mul mu (hspanmem hcpos hq') hU (hspanmem hncpos hp') hV
    (show q' * rationalPoints.map B.centralizer.j z * p' =
        (List.ofFn u).prod * rationalPoints.map B.centralizer.j t₀ * (List.ofFn v).prod by
      rw [hz, hpq, heq])
  obtain ⟨r, hr, hur⟩ := B.exists_eq_orderedBlock_coordinate x d (-mu) aneg hanegi haneg u hu
    hcpos (hqu ▸ hq')
  obtain ⟨s, hs, hvs⟩ := B.exists_eq_orderedBlock_coordinate x d mu apos haposi hapos v hv
    hncpos (hpv ▸ hp')
  rw [← hpq]
  refine Set.mul_mem_mul (Set.mul_mem_mul ?_ ?_) ?_
  · refine B.mem_depthRootBlock_of_mem_filtrationBlock_of_zero x d g hd hdg hc hgc hg2c
      (aneg r).2 hr hq' ?_
    rw [hqu, hur]
    exact hu r
  · rw [← hz, hzt]
    refine Subgroup.mem_map_of_mem _ ?_
    rw [hg0]
    rwa [hd0] at ht₀
  · refine B.mem_depthRootBlock_of_mem_filtrationBlock_of_zero x d g hd hdg hnc hgnc hg2nc
      (apos s).2 hs hp' ?_
    rw [hpv, hvs]
    exact hv s

end Langlands.Geometry.Building.MaximalUnramified.BuildingData
