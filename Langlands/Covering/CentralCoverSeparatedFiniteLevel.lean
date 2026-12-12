import Langlands.Covering.CentralCoverConvolutionApproximation
import Langlands.Covering.CentralCoverCompactProfiles
import Langlands.Global.AdelicEisensteinFiniteCompactChangeProof
import Langlands.Global.InfiniteAdelicCompactComponentCoverageProof
import Mathlib.GroupTheory.Commutator.Basic

/-! # Finite levels normalized by the cover over their finite projection -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter Set Topology
open scoped Classical CategoryTheory.MonObj Pointwise commutatorElement

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)

local notation "A" => AdelicGroupPoints F G
local notation "A∞" => InfiniteAdelicGroupPoints F G
local notation "Af" => FiniteAdelicGroupPoints F G
local notation "πf" => MonoidHom.comp (ContinuousMonoidHom.toMonoidHom (finite F G)) π

private theorem commute_projectedFactors {x l : E} (hx : finite F G (π x) = 1)
    (hl : infinite F G (π l) = 1) : Commute (π x) (π l) := by
  show π x * π l = π l * π x
  apply (split F G).injective
  simp only [map_mul, split_apply, hx, hl]
  exact Prod.ext (by simp) (by simp)

include hπ in
private theorem commute_of_same_projection {x y l : E} (hxy : π x = π y)
    (hy : Commute y l) : Commute x l := by
  have hker : x * y⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, mul_inv_cancel]
  have hcentral : Commute (x * y⁻¹) l :=
    (Subgroup.mem_center_iff.mp (hπ.ker_le_center hker) l).symm
  simpa only [inv_mul_cancel_right] using hcentral.mul_left hy

include hπ in
private theorem isClopen_commutingInfiniteLifts {l : E} (hl : infinite F G (π l) = 1) :
    IsClopen {a : A∞ | ∃ x : E, π x = ofInfinite F G a ∧ Commute x l} := by
  let := hπ.t2Space
  let S : Set A∞ := {a | ∃ x : E, π x = ofInfinite F G a ∧ Commute x l}
  let c (x : E) := ⁅x, l⁆
  have hc : Continuous c := by
    unfold c
    simp only [commutatorElement_def]
    fun_prop
  obtain ⟨o, ho, hπo⟩ := hπ.isCoveringMap.isLocalHomeomorph (1 : E)
  have hker (x : E) {a : A∞} (hx : π x = ofInfinite F G a) : π (c x) = 1 := by
    rw [show c x = ⁅x, l⁆ from rfl, map_commutatorElement]
    exact commutatorElement_eq_one_iff_commute.mpr
      (commute_projectedFactors (by rw [hx, finite_ofInfinite]) hl)
  have hOpen (V : Set E) (hV : IsOpen V) :
      IsOpen ((ofInfinite F G) ⁻¹' (π '' (c ⁻¹' V))) :=
    (hπ.isCoveringMap.isOpenMap _ (hV.preimage hc)).preimage (ofInfinite F G).continuous
  have hS : S = (ofInfinite F G) ⁻¹' (π '' (c ⁻¹' o.source)) := by
    ext a
    constructor
    · rintro ⟨x, hx, hxl⟩
      have he : c x = 1 := commutatorElement_eq_one_iff_commute.mpr hxl
      exact ⟨x, show c x ∈ o.source from he.symm ▸ ho, hx⟩
    · rintro ⟨x, hx, hxa⟩
      have he : c x = 1 := o.injOn hx ho (by
        rw [← congrFun hπo (c x), ← congrFun hπo (1 : E), hker x hxa, map_one])
      exact ⟨x, hxa, commutatorElement_eq_one_iff_commute.mp he⟩
  have hSc : Sᶜ = (ofInfinite F G) ⁻¹' (π '' (c ⁻¹' ({1} : Set E)ᶜ)) := by
    ext a
    constructor
    · intro ha
      obtain ⟨x, hx⟩ := hπ.surjective (ofInfinite F G a)
      refine ⟨x, ?_, hx⟩
      intro he
      exact ha ⟨x, hx, commutatorElement_eq_one_iff_commute.mp (show c x = 1 from he)⟩
    · rintro ⟨x, hx, hxa⟩ ⟨y, hya, hyl⟩
      exact hx (commutatorElement_eq_one_iff_commute.mpr
        (commute_of_same_projection hπ (hxa.trans hya.symm) hyl))
  change IsClopen S
  exact ⟨isOpen_compl_iff.mp (hSc.symm ▸ hOpen _ isClosed_singleton.isOpen_compl),
    hS.symm ▸ hOpen _ o.open_source⟩

include hπ in
/-- The finite projection of a covering finite level is open. -/
theorem isOpen_finiteProjection_of_isFiniteLevelSubgroup {L : Subgroup E}
    (hL : IsFiniteLevelSubgroup π L) : IsOpen (L.map πf : Set Af) := by
  obtain ⟨U, hU, hUL⟩ := hL.2
  have hπU : π '' U ∈ 𝓝 (1 : A) := by
    simpa only [map_one] using hπ.isCoveringMap.isOpenMap.image_mem_nhds hU
  have hfin : ofFinite F G ⁻¹' (π '' U) ∈ 𝓝 (1 : Af) := by
    apply (ofFinite F G).continuous.continuousAt.preimage_mem_nhds
    change π '' U ∈ 𝓝 (ofFinite F G 1)
    rwa [map_one]
  apply (L.map πf).isOpen_of_mem_nhds
  refine mem_of_superset hfin ?_
  rintro b ⟨x, hx, hxb⟩
  have hxInf : infinite F G (π x) = 1 := by rw [hxb, infinite_ofFinite]
  exact ⟨x, hUL x hx hxInf, by change finite F G (π x) = b; rw [hxb, finite_ofFinite]⟩

section MaximalCompact

variable (K : Subgroup (AdelicGroupPoints F G)) (hmax : IsMaximalCompactSubgroup F G K)

local notation "Kinf" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G)) K
local notation "K̃" => infiniteSubgroupPreimage π Kinf

/-- Every finite level contains a compact finite level mapping into the maximal compact
and normalized by every element projecting over its own finite projection. -/
def CoverSeparatedFiniteLevelStatement : Prop :=
  have := ‹IsTopologicalGroup E›;
  have := ‹LocallyOfFiniteType G.X.hom›;
  have _ := hπ
  have _ := hmax
  IsConnectedReductive G →
  ∀ (L₀ : Subgroup E), IsFiniteLevelSubgroup π L₀ →
    ∃ L : Subgroup E, IsFiniteLevelSubgroup π L ∧ IsCompact (L : Set E) ∧
      L ≤ L₀ ∧ L ≤ K.comap π ∧ IsOpen (L.map πf : Set Af) ∧
      ∀ t : E, πf t ∈ L.map πf → ∀ l ∈ L, t⁻¹ * l * t ∈ L

theorem coverSeparatedFiniteLevel :
    CoverSeparatedFiniteLevelStatement hπ K hmax := by
  intro hG L₀ hL₀
  have hInf := hmax.isMaximalCompact_comap_ofInfinite
  have hKc : IsCompact (K̃ : Set E) := isCompact_infiniteSubgroupPreimage Kinf hπ hInf.1
  obtain ⟨o, ho, hπo⟩ := hπ.isCoveringMap.isLocalHomeomorph (1 : E)
  let S : Set (E × E) := {q | ⁅q.1, q.2⁆ ∈ o.source}
  have hSo : IsOpen S := o.open_source.preimage (f := fun q : E × E => ⁅q.1, q.2⁆) (by
    simp only [commutatorElement_def]
    fun_prop)
  have hKS : (K̃ : Set E) ×ˢ ({1} : Set E) ⊆ S := by
    rintro ⟨x, y⟩ ⟨_, hy⟩
    change y = 1 at hy
    subst y
    change ⁅x, (1 : E)⁆ ∈ o.source
    rw [commutatorElement_eq_one_iff_commute.mpr (Commute.one_right x)]
    exact ho
  obtain ⟨U, W, _, hWo, hKU, hone, hUW⟩ := generalized_tube_lemma hKc isCompact_singleton hSo hKS
  have hW : W ∈ 𝓝 (1 : E) := hWo.mem_nhds (hone (mem_singleton 1))
  obtain ⟨V, hV, hVR⟩ := hL₀.2
  have hKf : (fun x : E => finite F G (π x)) ⁻¹' (K.map (finite F G).toMonoidHom : Set Af) ∈ 𝓝 1 :=
    ((IsMaximalCompactSubgroup.isOpen_finite F G K hmax).preimage
      ((finite F G).continuous.comp hπ.isCoveringMap.continuous)).mem_nhds (by
        change finite F G (π 1) ∈ K.map (finite F G).toMonoidHom
        simp only [map_one]
        exact Subgroup.one_mem _)
  obtain ⟨L, hL, hLc, hLW⟩ := exists_compactFiniteLevel_subset hπ (inter_mem (inter_mem hW hV) hKf)
  have hLK : L ≤ K.comap π := by
    intro l hl
    change π l ∈ K
    refine (hmax.mem_iff _).2 ⟨by rw [hL.1 l hl, map_one]; exact K.one_mem, ?_⟩
    obtain ⟨k, hk, hkl⟩ := (hLW hl).2
    change finite F G k = finite F G (π l) at hkl
    rw [← hkl]
    exact ((hmax.mem_iff k).1 hk).2
  have hcomm (l : E) (hl : l ∈ L) (x : E) (hx : finite F G (π x) = 1) : Commute x l := by
    have hπx : ofInfinite F G (infinite F G (π x)) = π x := by
      rw [ofInfinite_eq_pair, ← hx, pair_projections]
    obtain ⟨k, hk, hxk⟩ := infiniteAdelicCompactComponentCoverage F G hG Kinf hInf (infinite F G (π x))
    obtain ⟨y, hy⟩ := hπ.surjective (ofInfinite F G k)
    have hyK : y ∈ K̃ := ⟨k, hk, hy.symm⟩
    have hcSource : ⁅y, l⁆ ∈ o.source :=
      hUW (show (y, l) ∈ U ×ˢ W from ⟨hKU hyK, (hLW hl).1.1⟩)
    have hcOne : π ⁅y, l⁆ = 1 := by
      rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
      apply commute_projectedFactors _ (hL.1 l hl)
      rw [hy, finite_ofInfinite]
    have he : ⁅y, l⁆ = 1 := o.injOn hcSource ho (by
      rw [← congrFun hπo ⁅y, l⁆, ← congrFun hπo (1 : E), hcOne, map_one])
    have hkS : ∃ z : E, π z = ofInfinite F G k ∧ Commute z l :=
      ⟨y, hy, commutatorElement_eq_one_iff_commute.mp he⟩
    obtain ⟨z, hz, hzl⟩ := (isClopen_commutingInfiniteLifts hπ (hL.1 l hl)).connectedComponent_subset
      hkS hxk
    exact commute_of_same_projection hπ (hπx.symm.trans hz.symm) hzl
  refine ⟨L, hL, hLc, fun l hl => hVR l (hLW hl).1.2 (hL.1 l hl), hLK,
    isOpen_finiteProjection_of_isFiniteLevelSubgroup hπ hL, ?_⟩
  intro t ht l hl
  obtain ⟨b, hb, hbt⟩ := ht
  let a := t * b⁻¹
  have ha : finite F G (π a) = 1 := by
    change πf (t * b⁻¹) = 1
    rw [map_mul, map_inv, hbt, mul_inv_cancel]
  have htab : a * b = t := inv_mul_cancel_right _ _
  have hal : a⁻¹ * l * a = l := by
    rw [mul_assoc, ← (hcomm l hl a ha).eq, inv_mul_cancel_left]
  have heq : t⁻¹ * l * t = b⁻¹ * l * b := by
    calc
      t⁻¹ * l * t = b⁻¹ * (a⁻¹ * l * a) * b := by rw [← htab, mul_inv_rev]; simp only [mul_assoc]
      _ = b⁻¹ * l * b := by rw [hal]
  rw [heq]
  exact L.mul_mem (L.mul_mem (L.inv_mem hb) hl) hb

end MaximalCompact

end Langlands.Covering.CentralCover
