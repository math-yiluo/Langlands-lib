import Langlands.Ngo.RootElimination
import Langlands.Ngo.RootTranslationProof
import Langlands.GroupScheme.Reductive.SplitBorelCell
import Langlands.GroupScheme.Lie.AffineBracketAdjoint
import Langlands.GroupScheme.Lie.TorusRegularElement

/-! # Conjugation in order of increasing root height -/

noncomputable section

universe u

open AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

namespace Langlands.Ngo
namespace RootElimination

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)
    (l : characterLattice p.torus →+ ℚ)

local notation "L" => Additive (lieKernel G k)
local notation "X" => characterLattice p.torus

/-- Pairing with the positive cocharacter: a positive multiple of the height on roots. -/
private def ht : X →ₗ[ℤ] ℤ := (latticePairing p.torus).flip p.positiveCocharacter

private theorem simple_pos (a : p.base.support) : 0 < ht p (p.rootDatum.root a) := by
  change 0 < latticePairing p.torus (p.rootDatum.root a) p.positiveCocharacter
  rw [p.latticePairing_root_positiveCocharacter,
    RootPairing.Base.height_one_of_mem_support a.property, mul_one]
  exact p.positiveScale_pos

/-- The sum of the weight spaces of the characters `χ` with `0 < ht p χ` and `0 ≤ l χ`. -/
private def positive : Submodule k L :=
  ⨆ β : {χ : X // 0 < ht p χ ∧ 0 ≤ l χ}, weightSpace p.inclusion β.val

/-- The sum of the weight spaces of the characters `χ` with `n < ht p χ` and `0 < l χ`. -/
private def errors (n : ℕ) : Submodule k L :=
  ⨆ α : {χ : X // (n : ℤ) < ht p χ ∧ 0 < l χ}, weightSpace p.inclusion α.val

private theorem errors_le (n : ℕ) : errors p l n ≤ positive p l := by
  refine iSup_le fun α => ?_
  exact le_iSup (fun β : {χ : X // 0 < ht p χ ∧ 0 ≤ l χ} =>
    weightSpace p.inclusion β.val) ⟨α.val, lt_of_le_of_lt (Int.natCast_nonneg n) α.2.1, α.2.2.le⟩

private theorem errors_eventually_bot : ∃ n, errors p l n = ⊥ := by
  classical
  let := Fintype.ofFinite p.rootIndex
  let f := fun i : p.rootIndex => (ht p (p.rootDatum.root i)).toNat
  refine ⟨Finset.univ.sup f, bot_unique (iSup_le fun α => ?_)⟩
  by_contra hn
  have hne : α.val ≠ 0 := fun e => (ne_of_gt α.property.2) (by rw [e, map_zero])
  have hr : α.val ∈ roots p.inclusion := ⟨hne, fun h => hn h.le⟩
  rw [← p.isRootDatum.2.1] at hr
  obtain ⟨i, hi⟩ := hr
  have hb : (ht p (p.rootDatum.root i)).toNat ≤ Finset.univ.sup f :=
    Finset.le_sup (f := f) (Finset.mem_univ i)
  rw [hi] at hb
  have := α.property.1
  omega

private theorem raise (n : ℕ) (α : X) (ha : (n : ℤ) < ht p α) (hl : 0 < l α)
    (g : Lie.AffinePoints G k)
    (hg : ∀ (β : X) (v : L), v ∈ weightSpace p.inclusion β →
      adjoint G k g v - v ∈ ⨆ m : ℕ, weightSpace p.inclusion (β + (m + 1) • α))
    (y : L) (hy : y ∈ positive p l) : adjoint G k g y - y ∈ errors p l (n + 1) := by
  refine Submodule.iSup_induction _
    (motive := fun z => adjoint G k g z - z ∈ errors p l (n + 1)) hy ?_ ?_ ?_
  · intro β z hz
    apply (show (⨆ m : ℕ, weightSpace p.inclusion (β.val + (m+1) • α)) ≤
      errors p l (n+1) from ?_) (hg β.val z hz)
    refine iSup_le fun m => ?_
    have hh : ((n + 1 : ℕ) : ℤ) < ht p (β.val + (m+1) • α) := by
      rw [map_add, add_smul, one_smul, map_add, map_nsmul]
      have hm : 0 ≤ m • ht p α := nsmul_nonneg (by omega) m
      have := β.property.1
      omega
    have hp : 0 < l (β.val + (m+1) • α) := by
      rw [map_add, map_nsmul]
      exact add_pos_of_nonneg_of_pos β.property.2 (nsmul_pos hl (Nat.succ_ne_zero m))
    unfold errors
    exact le_iSup_of_le ⟨_, hh, hp⟩ le_rfl
  · simp
  · intro a b ha hb
    rw [map_add, add_sub_add_comm]
    exact add_mem ha hb

variable (ξ : lieKernel p.torus.toGrp k)
    (hzero : ∀ i, (Lie.characterValue (p.rootDatum.root i) ξ.val : DualNumber k).snd = 0 ↔
      l (p.rootDatum.root i) = 0)

/-- Adding `e` to `toralVector p ξ + y` with `y` in `positive` can be undone by conjugation,
up to an error in `errors (n + 1)`. -/
private def Removable (n : ℕ) (e : L) : Prop :=
  e ∈ positive p l ∧ ∀ y ∈ positive p l, ∃ (g : Lie.AffinePoints G k) (z : L),
    z ∈ errors p l (n+1) ∧ adjoint G k g (toralVector p ξ + (y + e)) = toralVector p ξ + (y + z)

private theorem removable_zero (n : ℕ) : Removable p l ξ n 0 := by
  refine ⟨zero_mem _, fun y _ => ⟨1, 0, zero_mem _, ?_⟩⟩
  rw [map_one]
  rfl

private theorem removable_add (n : ℕ) (a b : L) (ha : Removable p l ξ n a)
    (hb : Removable p l ξ n b) : Removable p l ξ n (a+b) := by
  refine ⟨add_mem ha.1 hb.1, fun y hy => ?_⟩
  obtain ⟨g, z, hz, hg⟩ := ha.2 (y+b) (add_mem hy hb.1)
  obtain ⟨g', z', hz', hg'⟩ := hb.2 (y+z) (add_mem hy (errors_le p l (n+1) hz))
  refine ⟨g' * g, z + z', add_mem hz hz', ?_⟩
  rw [map_mul, Module.End.mul_apply, show y + (a + b) = y + b + a by abel, hg,
    add_right_comm y b z, hg', add_assoc y z z']

include hzero in
private theorem removable (n : ℕ) (e : L) (he : e ∈ errors p l n) : Removable p l ξ n e := by
  refine Submodule.iSup_induction _ (motive := Removable p l ξ n) he ?_
    (removable_zero p l ξ n) (removable_add p l ξ n)
  intro α v hv
  by_cases hbot : weightSpace p.inclusion α.val = ⊥
  · rw [hbot, Submodule.mem_bot] at hv
    exact hv.symm ▸ removable_zero p l ξ n
  have hr : α.val ∈ roots p.inclusion :=
    ⟨fun e => (ne_of_gt α.property.2) (by rw [e, map_zero]), hbot⟩
  have hn : (Lie.characterValue α.val ξ.val : DualNumber k).snd ≠ 0 := by
    have h := hr
    rw [← p.isRootDatum.2.1] at h
    obtain ⟨i, hi⟩ := h
    rw [← hi, Ne, hzero, hi]
    exact ne_of_gt α.property.2
  have hv' : v ∈ positive p l := errors_le p l n (Submodule.mem_iSup_of_mem α hv)
  obtain ⟨g, hg, hu⟩ := rootTranslation p ξ α.val hr hn (-v) (neg_mem hv)
  refine ⟨hv', fun y hy => ⟨g, adjoint G k g (y+v) - (y+v),
    raise p l n α.val α.property.1 α.property.2 g hu (y+v) (add_mem hy hv'), ?_⟩⟩
  rw [map_add, hg]
  abel

include hzero in
private theorem eliminate (y e : L) (hy : y ∈ positive p l) (he : e ∈ errors p l 0) :
    ∃ g : Lie.AffinePoints G k, adjoint G k g (toralVector p ξ + (y+e)) = toralVector p ξ + y := by
  have step (n : ℕ) : ∃ (g : Lie.AffinePoints G k) (z : L), z ∈ errors p l n ∧
      adjoint G k g (toralVector p ξ + (y+e)) = toralVector p ξ + (y+z) := by
    induction n with
    | zero =>
      refine ⟨1, e, he, ?_⟩
      rw [map_one]
      rfl
    | succ n ih =>
      obtain ⟨g, z, hz, hg⟩ := ih
      obtain ⟨g', z', hz', hg'⟩ := (removable p l ξ hzero n z hz).2 y hy
      refine ⟨g' * g, z', hz', ?_⟩
      rw [map_mul, Module.End.mul_apply, hg, hg']
  obtain ⟨n, hn⟩ := errors_eventually_bot p l
  obtain ⟨g, z, hz, hg⟩ := step n
  rw [hn, Submodule.mem_bot] at hz
  exact ⟨g, by rwa [hz, add_zero] at hg⟩

include hzero in
private theorem commute (S : Finset p.base.support)
    (hS : ∀ i ∈ S, l (p.rootDatum.root i) = 0) :
    ⁅toralVector p ξ, partialPrincipalPlus p S⁆ = 0 := by
  let := p.isConnectedReductive.smooth
  let C := Lie.finiteCoordinates G
  let E := C.equiv (CommAlgCat.of k k)
  change LieAlgebra.ad k L (toralVector p ξ) (∑ i ∈ S, p.pinning.rootVector i) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  change ⁅toralVector p ξ, p.pinning.rootVector i⁆ = 0
  apply E.injective
  rw [map_zero]
  have h := Lie.adjointDifferentialFamily_targetMap_of_mem_weightSpace C p.inclusion
    (p.pinning.rootVector_mem i) ξ
  rw [(hzero i).mpr (hS i hi), zero_smul] at h
  unfold E
  rw [← Lie.adjointDifferentialLieHom_apply_bracket C]
  exact h

end RootElimination

open RootElimination in
/-- Eliminate successively the positive roots outside the standard vanishing subsystem. -/
theorem rootElimination : RootEliminationStatement.{u} := by
  classical
  intro k _ G _ p ξ l hpos hzero
  let S := Finset.univ.filter (fun i : p.base.support => l (p.rootDatum.root i) = 0)
  have hS (i : p.base.support) : i ∈ S ↔ l (p.rootDatum.root i) = 0 := by simp [S]
  have hy : partialPrincipalPlus p S ∈ positive p l := by
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.mem_iSup_of_mem
      ⟨p.rootDatum.root i, simple_pos p i, hpos i i.property⟩ (p.pinning.rootVector_mem i)
  let e := ∑ i ∈ Sᶜ, p.pinning.rootVector i
  have he : e ∈ errors p l 0 := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hp : 0 < l (p.rootDatum.root i) :=
      lt_of_le_of_ne (hpos i i.property) fun h => (Finset.mem_compl.mp hi) ((hS i).mpr h.symm)
    exact Submodule.mem_iSup_of_mem
      ⟨p.rootDatum.root i, by simpa using simple_pos p i, hp⟩ (p.pinning.rootVector_mem i)
  obtain ⟨g, hg⟩ := eliminate p l ξ hzero (partialPrincipalPlus p S) e hy he
  refine ⟨g, S, hS, ?_, commute p l ξ hzero S (fun i hi => (hS i).mp hi), ?_⟩
  · rw [principalGrade, ite_eq_left rfl]
    exact SubgroupFunctor.mem_range.mpr ⟨ξ.val, rfl⟩
  · have hs : partialPrincipalPlus p S + e = principalPlus p :=
      Finset.sum_add_sum_compl S p.pinning.rootVector
    rwa [hs] at hg

end Langlands.Ngo

#print axioms Langlands.Ngo.rootElimination
