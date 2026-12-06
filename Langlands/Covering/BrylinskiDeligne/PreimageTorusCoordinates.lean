import Langlands.Covering.BrylinskiDeligne.SplitCoverCorootComparison
import Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergProjection
import Langlands.Covering.BrylinskiDeligne.LocalTorusCoverTame

/-! # Points of the preimage torus and their integrality

Let `C → G` be the simply connected cover of the derived group of a split connected reductive
group `G` with split torus `T`, and let `T_sc = C ×_G T` be the preimage torus.

* `exists_preimagePoint`: a point of `C(k)` over a point of `T(k)` comes from `T_sc(k)`.
* `eq_prod_scCoroot`: a point of `T_sc(k)` is the product `∏ α_i^∨(t_i)` of the simple-coroot
  points at its coordinates.
* `pinnedFullSteinbergProjection_torusWord_simple`: the torus word `h_α(x)` of a simple root maps
  to the simple-coroot point `α^∨(x)` of `T_sc` in `C(k)`.
* `charEval_mem_ker_orderHom`: over a nonarchimedean local field, characters of `T` take values
  of order zero on `T(𝒪)`.
* `mem_ker_orderHom_of_prod_mem_integralPoints`: if `∏ α_i^∨(t_i)` lies in `T(𝒪)`, every `t_i`
  has order zero.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne.LocalSplitCover

open SplitReductiveCoverAssembly ValuativeRel

set_option autoImplicit false

local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced

/-! ### The preimage torus -/

section Preimage

variable {k : Type u} [Field k]
  {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}

local notation "coverChoice" => p.derivedCoverChoice d π h
local notation "PreimagePoints" =>
  rationalPoints (CommGroupScheme.toGrp (AlgebraicFundamentalGroup.Choice.scTorus coverChoice))

omit [IsAffineHom C.X.hom] in
/-- A point of `C(k)` whose image in `G(k)` is the image of a point `x` of `T(k)` is the image of
a point of the preimage torus `T_sc = C ×_G T` lying over `x`. -/
theorem exists_preimagePoint (c : rationalPoints C) (x : rationalPoints p.torus.toGrp)
    (hcx : derivedMap (coverChoice) c = torusMap (coverChoice) x) :
    ∃ s : PreimagePoints,
      SplitCoverCorootComparison.scInclusion (p := p) (h := h) s = c ∧
        SplitCoverCorootComparison.scToTorus (p := p) (h := h) s = x := by
  have hpb := subgroupIntersection_isPullback ((coverChoice).covering ≫ (coverChoice).derivedInclusion)
    (coverChoice).inclusion
  exact ⟨hpb.lift c x hcx, hpb.lift_fst _ _ _, hpb.lift_snd _ _ _⟩

variable (q : p.DerivedCoverPinning d π h)

/-- A point of the preimage torus is the product of the simple-coroot points at its
coordinates. -/
theorem eq_prod_scCoroot (s : PreimagePoints) :
    s = ((Finset.univ : Finset q.pinning.base.support).toList.map
      fun i => SplitCoverCorootComparison.scCoroot q i
        (SplitCoverCorootComparison.coordinates q s i)).prod := by
  classical
  set t := SplitCoverCorootComparison.coordinates q s
  have ht : t = ((Finset.univ : Finset q.pinning.base.support).toList.map
      fun i => Pi.mulSingle i (t i)).prod := by
    rw [Finset.prod_map_toList, Finset.univ_prod_mulSingle]
  have hs : s = (SplitCoverCorootComparison.coordinates q).symm t :=
    ((SplitCoverCorootComparison.coordinates q).symm_apply_apply s).symm
  calc s = (SplitCoverCorootComparison.coordinates q).symm t := hs
    _ = (SplitCoverCorootComparison.coordinates q).symm
        (((Finset.univ : Finset q.pinning.base.support).toList.map
          fun i => Pi.mulSingle i (t i)).prod) := by rw [← ht]
    _ = _ := by
      rw [map_list_prod, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      exact SplitCoverCorootComparison.coordinates_symm_mulSingle q i (t i)

variable {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  (M : CD.toChevalleyData.ChevGroup k)

/-- The torus word `h_α(x)` of a simple root goes to the simple-coroot point of the preimage
torus in `C(k)`. -/
theorem pinnedFullSteinbergProjection_torusWord_simple (i : q.pinning.base.support) (x : kˣ) :
    pinnedFullSteinbergProjection q.pinning M
        (FullSteinbergGroup.torusWord (chevalleySteinbergData CD .atLeastTwo)
          (i : q.pinning.rootIndex) x) =
      SplitCoverCorootComparison.scInclusion (p := p) (h := h)
        (SplitCoverCorootComparison.scCoroot q i x) := by
  rw [SplitCoverCorootComparison.scInclusion_scCoroot, pinnedFullSteinbergProjection_torusWord]
  simp only [SplitPinning.simpleCorootPoint, MonoidHom.comp_apply, rationalPoints.map_apply,
    MulEquiv.coe_toMonoidHom, SplitPinning.corootHom_hom_hom, Category.assoc]

end Preimage

/-! ### Integral torus points -/

section Integrality

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] (p : SplitPinning G)

/-- A character takes values of order zero on `T(𝒪)`. -/
theorem charEval_mem_ker_orderHom (χ : characterLattice p.torus)
    {t : rationalPoints p.torus.toGrp} (ht : t ∈ LocalTorusCover.integralPoints p.torus) :
    p.charEval χ t ∈ (LocalTorusCover.orderHom F).ker := by
  have hle : LocalTorusCover.integralPoints p.torus ≤
      (LocalTorusCover.orderHom F).ker.comap (p.charEval χ) := by
    rw [LocalTorusCover.integralPoints, unitValueSubgroup, Subgroup.closure_le]
    rintro _ ⟨y, u, hu, rfl⟩
    change p.charEval χ (p.torusCocharacterPoint y u) ∈ (LocalTorusCover.orderHom F).ker
    rw [p.charEval_torusCocharacterPoint]
    exact zpow_mem hu _
  exact hle ht

/-- **Integral products of simple coroots.** If a product `∏ α_i^∨(t_i)` of simple-coroot values
lies in `T(𝒪)`, every `t_i` has order zero: its valuation `∑ ord(t_i) α_i^∨` in the cocharacter
lattice vanishes, and the simple coroots are linearly independent. -/
theorem mem_ker_orderHom_of_prod_mem_integralPoints {I : Type*} [Fintype I]
    (e : I ↪ p.base.support) (t : I → Fˣ)
    (ht : ((Finset.univ : Finset I).toList.map fun i =>
      TorusSymbol.cocharacterPoint (p.rootDatum.coroot (e i)) (t i)).prod ∈
        LocalTorusCover.integralPoints p.torus) (i : I) :
    t i ∈ (LocalTorusCover.orderHom F).ker := by
  have hv := unitValueSubgroup_le_ker_cocharacterValuation p.isSplitTorus
    (LocalTorusCover.orderHom F) ht
  rw [MonoidHom.mem_ker, map_list_prod, List.map_map, Finset.prod_map_toList] at hv
  simp only [Function.comp_apply, TorusSymbol.cocharacterValuation_cocharacterPoint] at hv
  rw [← ofAdd_sum, ofAdd_eq_one] at hv
  have hli : LinearIndependent ℤ fun j : I => p.rootDatum.coroot (e j) :=
    p.base.linearIndepOn_coroot.comp e e.injective
  have h0 := Fintype.linearIndependent_iff.mp hli _ hv i
  rw [MonoidHom.mem_ker]
  exact Multiplicative.toAdd.injective h0

end Integrality

end Langlands.Covering.BrylinskiDeligne.LocalSplitCover
