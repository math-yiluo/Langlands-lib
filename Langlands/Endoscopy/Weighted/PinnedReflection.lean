import Langlands.Endoscopy.Weighted.PinnedRoots
import Mathlib.Tactic.Module

/-! # An elementary pinned transition over the field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo
open Langlands.GroupScheme.Lie Langlands.GroupScheme.LocalSplitCell
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted.PinnedOrbit

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 120000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {c : p.base.support → ℤ}

local notation "L" => Additive (lieKernel G k)

/-- The higher multiples of a root have zero weight space. -/
private theorem higher_zero (a : p.rootIndex) (m : ℕ) :
    weightSpace p.inclusion ((m + 2) • p.rootDatum.root a) = ⊥ := by
  have hr : p.rootDatum.root a ∈ roots p.inclusion := p.isRootDatum.2.1 ▸ Set.mem_range_self a
  have h := p.hasNoHigherRoots a (m + 2) (by omega)
  rw [relativeRoots_eq_roots] at h
  exact of_not_not fun e => h ⟨p.isSplitTorus.nsmul_ne_zero hr.1 (by omega), e⟩

/-- For distinct simple roots, `β - nα` would have to remain positive, but
its height is at most zero when `n ≥ 1`. -/
private theorem mixed_zero (a b : p.base.support) (hne : b ≠ a) (m : ℕ) :
    weightSpace p.inclusion (-p.rootDatum.root b + (m + 1) • p.rootDatum.root a) = ⊥ := by
  have := p.isReduced
  have hba : b.val ≠ a.val := fun h => hne (Subtype.ext h)
  have hn : -p.rootDatum.root b + (m + 1) • p.rootDatum.root a ≠ 0 := by
    intro h
    have he := (neg_add_eq_zero.mp h)
    cases m with
    | zero => exact hba (p.rootDatum.root.injective (by simpa using he))
    | succ m =>
      have hr := p.hasNoHigherRoots a (m + 2) (by omega)
      rw [relativeRoots_eq_roots, ← p.isRootDatum.2.1] at hr
      exact hr ⟨b, he⟩
  by_contra h
  have hr : -p.rootDatum.root b + (m + 1) • p.rootDatum.root a ∈ roots p.inclusion := ⟨hn, h⟩
  rw [← p.isRootDatum.2.1, ← RootPairing.neg_mem_range_root_iff] at hr
  obtain ⟨i, hi⟩ := hr
  rw [neg_add, neg_neg, ← natCast_zsmul, ← neg_smul] at hi
  have hp := RootPairing.Base.IsPos.add_zsmul hba
    (p.base.isPos_of_mem_support b.property) a.property hi
  rw [RootPairing.Base.isPos_iff, p.base.height_add_zsmul hi,
    p.base.height_one_of_mem_support a.property, p.base.height_one_of_mem_support b.property, smul_eq_mul, mul_one] at hp
  omega

/-- The remaining quadratic term in the opposite tangent is determined by
bracket preservation on the coroot and opposite tangent. -/
private theorem quadratic {V : Type*} [LieRing V] [LieAlgebra k V] (t : k) (h2 : (2 : k) ≠ 0)
    (E F C R : V) (hEF : ⁅E, F⁆ = C) (hCE : ⁅C, E⁆ = (2 : k) • E)
    (hCF : ⁅C, F⁆ = (-2 : k) • F) (hCR : ⁅C, R⁆ = (2 : k) • R) (hER : ⁅E, R⁆ = 0)
    (hb : ⁅C + (2 * t) • E, F - t • C + R⁆ = (-2 : k) • (F - t • C + R)) :
    R = -(t ^ 2) • E := by
  apply sub_eq_zero.mp
  have he : ⁅E, C⁆ = -((2 : k) • E) := by rw [← lie_skew, hCE]
  have hz : (2 * 2 : k) • (R - -(t ^ 2) • E) = 0 := by
    calc
      _ = ⁅C + (2 * t) • E, F - t • C + R⁆ - (-2 : k) • (F - t • C + R) := by
        rw [add_lie, smul_lie, lie_add, lie_add, lie_sub, lie_sub, lie_smul, lie_smul,
          lie_self, hEF, hCF, hCR, hER, he]
        module
      _ = 0 := sub_eq_zero.mpr hb
  rw [← inv_smul_smul₀ (mul_ne_zero h2 h2) (R - -(t ^ 2) • E), hz, smul_zero]

variable {a : p.base.support} {E F : Additive (lieKernel G k)} {t : k} {g : AffinePoints G k}

/-- The first-order estimate specialized to the tangent `-t E`. -/
private def Expansion (p : SplitPinning G) (a : p.base.support) (t : k) (E : L)
    (g : AffinePoints G k) : Prop :=
  ∀ (β : characterLattice p.torus) (v : L), v ∈ weightSpace p.inclusion β →
    adjoint G k g v - v - ⁅(-t) • E, v⁆ ∈
      ⨆ m : ℕ, weightSpace p.inclusion (β + (m + 2) • p.rootDatum.root a)

private theorem toral_action (h : Expansion p a t E g) {H : L}
    (hH : H ∈ weightSpace p.inclusion 0) {d : k} (hd : ⁅H, E⁆ = d • E) :
    adjoint G k g H = H + (d * t) • E := by
  have hzero : (⨆ m : ℕ, weightSpace p.inclusion ((m + 2) • p.rootDatum.root a)) = ⊥ := by
    apply bot_unique
    exact iSup_le fun m => (higher_zero (p := p) a m).le
  have hb := h 0 H hH
  simp only [zero_add, hzero, Submodule.mem_bot, sub_eq_zero] at hb
  rw [smul_lie, ← lie_skew, hd] at hb
  rw [sub_eq_iff_eq_add.mp hb]
  rw [neg_smul, smul_neg, neg_neg, smul_smul, mul_comm, add_comm]

private theorem opposite_action (hw : IsUnit (Nat.card p.rootDatum.weylGroup : k))
    (h : Expansion p a t E g) (hE : E ∈ weightSpace p.inclusion (p.rootDatum.root a))
    (hF : F ∈ weightSpace p.inclusion (-p.rootDatum.root a)) (hEF : ⁅E, F⁆ = corootH p a) :
    adjoint G k g F = F - t • corootH p a + -(t ^ 2) • E := by
  have := p.isConnectedReductive.smooth
  let R := adjoint G k g F - F - ⁅(-t) • E, F⁆
  have hR : R ∈ weightSpace p.inclusion (p.rootDatum.root a) := by
    apply (show (⨆ m : ℕ, weightSpace p.inclusion
      (-p.rootDatum.root a + (m + 2) • p.rootDatum.root a)) ≤
      weightSpace p.inclusion (p.rootDatum.root a) from ?_) (h _ _ hF)
    refine iSup_le fun m => ?_
    rw [succ_nsmul', neg_add_cancel_left]
    cases m with
    | zero => rw [Nat.zero_add, one_smul]
    | succ m => rw [higher_zero (p := p) a m]; exact bot_le
  have her : ⁅E, R⁆ = 0 := by
    have he := lie_mem_weightSpace_add p.inclusion hE hR
    have h2 := higher_zero (p := p) a 0
    rw [Nat.zero_add] at h2
    rw [← two_smul ℕ, h2, Submodule.mem_bot] at he
    exact he
  have hCF : ⁅corootH p a, F⁆ = (-2 : k) • F := by
    rw [corootH_eq, toral_bracket _ hF, characterValue_cocharacterTangent_snd,
      map_neg, LinearMap.neg_apply, ← p.isRootDatum.1, p.rootDatum.root_coroot_two,
      Int.cast_neg, Int.cast_ofNat]
  have hC : corootH p a ∈ weightSpace p.inclusion 0 := by
    rw [corootH_eq]
    exact targetMap_mem_weightSpace_zero p.inclusion _
  have hCE := coroot_bracket a hE
  have hgC := toral_action h hC hCE
  have hgF : adjoint G k g F = F - t • corootH p a + R := by
    unfold R
    rw [smul_lie, hEF, neg_smul]
    abel
  have hb := (adjoint_lie k g (corootH p a) F).symm
  rw [hCF, map_smul, hgC, hgF] at hb
  rw [hgF, quadratic t (two_ne_zero hw a) E F _ R hEF hCE hCF (coroot_bracket a hR) her hb]

private theorem mixed_action (h : Expansion p a t E g)
    (hE : E ∈ weightSpace p.inclusion (p.rootDatum.root a)) {b : p.base.support}
    (hne : b ≠ a) (hF : F ∈ weightSpace p.inclusion (-p.rootDatum.root b)) :
    adjoint G k g F = F := by
  have hz : (⨆ m : ℕ, weightSpace p.inclusion
      (-p.rootDatum.root b + (m + 1) • p.rootDatum.root a)) = ⊥ := by
    apply bot_unique
    exact iSup_le fun m => (mixed_zero a b hne m).le
  have he := KostantRootAction.shifted_of_firstOrder p
    (Submodule.smul_mem _ (-t) hE) h _ _ hF
  rwa [hz, Submodule.mem_bot, sub_eq_zero] at he

local instance : IsAffineHom (Ga k).X.hom := VectorGroup.isAffineHom_groupScheme _ 1

/-- The only term of the negative sum that changes is the one opposite `a`. -/
private theorem lowering_action (hw : IsUnit (Nat.card p.rootDatum.weylGroup : k))
    (r : KostantRootMaps p c)
    (h : Expansion p a t (targetMapLinear (r.pos a) k (gaEpsilon k)) g) :
    adjoint G k g r.lowering - r.lowering =
      -(t • corootH p a) + -(t ^ 2) • targetMapLinear (r.pos a) k (gaEpsilon k) := by
  classical
  have := p.isConnectedReductive.smooth
  have hE := LinkedRoots.tangent_mem (r.pos_weight a)
  rw [KostantRootMaps.lowering, map_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · rw [opposite_action hw h hE (LinkedRoots.tangent_mem (r.neg_weight a))
      (LinkedRoots.bracket_eq (r.relation a))]
    abel
  · intro b _ hne
    exact sub_eq_zero.mpr (mixed_action h hE hne (LinkedRoots.tangent_mem (r.neg_weight b)))

/-- A positive root point carries the shifted element to the one with
Cartan component reflected in `a`. -/
theorem simple (hw : IsUnit (Nat.card p.rootDatum.weylGroup : k)) (r : KostantRootMaps p c)
    (z : RegularCartan p) (a : p.base.support) :
    InPinnedCell p r.lowering z.vector
      (z.vector - z.x (toralLinear k (p.rootDatum.root a)) • corootH p a + r.lowering) := by
  let t := z.x (toralLinear k (p.rootDatum.root a))
  let E := targetMapLinear (r.pos a) k (gaEpsilon k)
  have hE : E ∈ weightSpace p.inclusion (p.rootDatum.root a) :=
    LinkedRoots.tangent_mem (r.pos_weight a)
  have hr : p.rootDatum.root a ∈ roots p.inclusion := p.isRootDatum.2.1 ▸ Set.mem_range_self a.val
  obtain ⟨g, hg, h⟩ := KostantRootAction.firstOrder p _ hr _ (Submodule.smul_mem _ (-t) hE)
  have hpos : 0 < latticePairing p.torus (p.rootDatum.root a) p.positiveCocharacter := by
    rw [p.latticePairing_root_positiveCocharacter, p.base.height_one_of_mem_support a.property,
      mul_one]
    exact p.positiveScale_pos
  refine ⟨g, RelativeRoot.subgroup_le_dynamicUnipotent p.inclusion p.positiveCocharacter hpos _ hg,
    ?_⟩
  have hbr : ⁅z.vector, E⁆ = t • E := by
    rw [RegularCartan.vector, toral_bracket _ hE, ← z.tangent]
  have hact : Expansion p a t E g := h
  have hH := toral_action hact (targetMap_mem_weightSpace_zero p.inclusion z.ξ) hbr
  change adjoint G k g z.vector = z.vector + (t * t) • E at hH
  have hf := lowering_action hw r hact
  change adjoint G k g r.lowering - r.lowering = -(t • corootH p a) + -(t ^ 2) • E at hf
  rw [map_add, hH, sub_eq_iff_eq_add.mp hf, neg_smul, sq]
  change _ = z.vector - t • corootH p a + r.lowering
  abel

end Langlands.Endoscopy.Weighted.PinnedOrbit
