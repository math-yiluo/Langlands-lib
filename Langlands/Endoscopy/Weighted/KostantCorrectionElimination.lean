import Langlands.Endoscopy.Weighted.KostantCorrectionChamber
import Langlands.Endoscopy.Weighted.KostantRootAction

/-! # Eliminating root components in two adjacent negative chambers -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy.Weighted.KostantTransition

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 150000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {c : p.base.support → ℤ}
  (r : KostantRootMaps p c) (a : p.base.support)

local notation "L" => Additive (lieKernel G k)
local notation "X" => characterLattice p.torus

/-- Terms above depth `n` with strictly positive wall degree. -/
def errors (n : ℕ) : Submodule k L :=
  ⨆ α : {χ : X // (n : ℤ) < depth p χ ∧ 0 < wall a χ}, weightSpace p.inclusion α.val

theorem space_le_errors {α : X} {n : ℕ} (hd : (n : ℤ) < depth p α) (hw : 0 < wall a α) :
    weightSpace p.inclusion α ≤ errors a n := by
  unfold errors
  exact le_iSup_of_le ⟨α, hd, hw⟩ le_rfl

private theorem errors_le (n : ℕ) : errors a n ≤ errors a 0 := by
  refine iSup_le fun α => space_le_errors a ?_ α.property.2
  have := α.property.1
  omega

private theorem errors_eventually_bot : ∃ n, errors a n = ⊥ := by
  let := Fintype.ofFinite p.rootIndex
  let f := fun i : p.rootIndex => (depth p (p.rootDatum.root i)).toNat
  refine ⟨Finset.univ.sup f, bot_unique (iSup_le fun α => ?_)⟩
  by_contra hn
  have hne : α.val ≠ 0 := fun e => (ne_of_gt α.property.2) (by rw [e, map_zero])
  have hr : α.val ∈ roots p.inclusion := ⟨hne, fun h => hn h.le⟩
  rw [← p.isRootDatum.2.1] at hr
  obtain ⟨i, hi⟩ := hr
  have hb : (depth p (p.rootDatum.root i)).toNat ≤ Finset.univ.sup f :=
    Finset.le_sup (f := f) (Finset.mem_univ i)
  rw [hi] at hb
  have := α.property.1
  omega

private theorem raise (n : ℕ) (α : X) (ha : (n : ℤ) < depth p α) (hw : 0 < wall a α)
    (g : Lie.AffinePoints G k)
    (hg : ∀ (β : X) (v : L), v ∈ weightSpace p.inclusion β →
      adjoint G k g v - v ∈ ⨆ m : ℕ, weightSpace p.inclusion (β + (m + 1) • α))
    (y : L) (hy : y ∈ errors a 0) : adjoint G k g y - y ∈ errors a (n + 1) := by
  refine Submodule.iSup_induction _
    (motive := fun z => adjoint G k g z - z ∈ errors a (n + 1)) hy ?_ ?_ ?_
  · intro β z hz
    apply (show (⨆ m : ℕ, weightSpace p.inclusion (β.val + (m+1) • α)) ≤
      errors a (n+1) from ?_) (hg β.val z hz)
    refine iSup_le fun m => space_le_errors a ?_ ?_
    · rw [map_add, add_smul, one_smul, map_add, map_nsmul]
      have hm : 0 ≤ m • depth p α := nsmul_nonneg (by omega) m
      have := β.property.1
      omega
    · rw [map_add, map_nsmul]
      exact add_pos β.property.2 (nsmul_pos hw (Nat.succ_ne_zero m))
  · simp
  · intro b d hb hd
    rw [map_add, add_sub_add_comm]
    exact add_mem hb hd

variable (z : RegularCartan p) (m : Lie.AffinePoints G k)

/-- The extra summand `e` can be removed while disturbing any other summands
only above depth `n+1`. -/
private def Removable (n : ℕ) (e : L) : Prop :=
  e ∈ errors a 0 ∧ ∀ y ∈ errors a 0, ∃ g ∈ common p m, ∃ q ∈ errors a (n+1),
    adjoint G k g (z.vector + (y + e)) = z.vector + (y + q)

private theorem removable_zero (n : ℕ) : Removable a z m n 0 := by
  refine ⟨zero_mem _, fun y _ => ⟨1, one_mem _, 0, zero_mem _, ?_⟩⟩
  rw [map_one]
  rfl

private theorem removable_add (n : ℕ) (b d : L) (hb : Removable a z m n b)
    (hd : Removable a z m n d) : Removable a z m n (b+d) := by
  refine ⟨add_mem hb.1 hd.1, fun y hy => ?_⟩
  obtain ⟨g, hg, q, hq, eq⟩ := hb.2 (y+d) (add_mem hy hd.1)
  obtain ⟨g', hg', q', hq', eq'⟩ := hd.2 (y+q) (add_mem hy (errors_le a (n+1) hq))
  refine ⟨g' * g, mul_mem hg' hg, q + q', add_mem hq hq', ?_⟩
  rw [map_mul, Module.End.mul_apply, show y + (b + d) = y + d + b by abel, eq,
    add_right_comm y d q, eq', add_assoc y q q']

private def ContainsRoots : Prop :=
  ∀ (α : X), α ∈ roots p.inclusion → 0 < depth p α → 0 < wall a α →
    ∀ {g : Lie.AffinePoints G k}, g ∈ (RelativeRoot.subgroup p.inclusion α).carrier _ →
      g ∈ common p m

variable (hm : ContainsRoots a m)

include hm in
private theorem removable (n : ℕ) (e : L) (he : e ∈ errors a n) : Removable a z m n e := by
  refine Submodule.iSup_induction _ (motive := Removable a z m n) he ?_
    (removable_zero a z m n) (removable_add a z m n)
  intro α v hv
  by_cases hbot : weightSpace p.inclusion α.val = ⊥
  · rw [hbot, Submodule.mem_bot] at hv
    exact hv.symm ▸ removable_zero a z m n
  have hr : α.val ∈ roots p.inclusion :=
    ⟨fun e => (ne_of_gt α.property.2) (by rw [e, map_zero]), hbot⟩
  have hn : (Lie.characterValue α.val z.ξ.val : DualNumber k).snd ≠ 0 := by
    have h := hr
    rw [← p.isRootDatum.2.1] at h
    obtain ⟨i, hi⟩ := h
    rw [← hi, ← z.tangent]
    exact z.regular i
  have hv' : v ∈ errors a 0 := errors_le a n (Submodule.mem_iSup_of_mem α hv)
  obtain ⟨g, hg, htr, hu⟩ := KostantRootAction.rootTranslation p z.ξ α.val hr hn (-v) (neg_mem hv)
  have h := hm α.val hr (lt_of_le_of_lt (Int.natCast_nonneg n) α.property.1) α.property.2 hg
  refine ⟨hv', fun y hy => ⟨g, h, adjoint G k g (y+v) - (y+v),
    raise a n α.val α.property.1 α.property.2 g hu (y+v) (add_mem hy hv'), ?_⟩⟩
  rw [RegularCartan.vector, map_add, htr]
  abel

include hm in
private theorem eliminate (e : L) (he : e ∈ errors a 0) :
    ∃ v ∈ common p m, adjoint G k v z.vector = z.vector + e := by
  have step (n : ℕ) : ∃ g ∈ common p m, ∃ q ∈ errors a n,
      adjoint G k g (z.vector + e) = z.vector + q := by
    induction n with
    | zero =>
      refine ⟨1, one_mem _, e, he, ?_⟩
      rw [map_one]
      rfl
    | succ n ih =>
      obtain ⟨g, hg, q, hq, eq⟩ := ih
      obtain ⟨g', hg', q', hq', eq'⟩ := (removable a z m hm n q hq).2 0 (zero_mem _)
      rw [zero_add, zero_add] at eq'
      exact ⟨g' * g, mul_mem hg' hg, q', hq', by rw [map_mul, Module.End.mul_apply, eq, eq']⟩
  obtain ⟨n, hn⟩ := errors_eventually_bot a
  obtain ⟨g, hg, q, hq, eq⟩ := step n
  rw [hn, Submodule.mem_bot] at hq
  rw [hq, add_zero] at eq
  refine ⟨g⁻¹, inv_mem hg, ?_⟩
  calc
    _ = adjoint G k g⁻¹ (adjoint G k g (z.vector + e)) := congrArg _ eq.symm
    _ = _ := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem lift_errors (hc : GoodCharacteristic k p.base) (e : L) (he : e ∈ errors a 0) :
    ∃ v ∈ common p ((cartanCoroot p a (z.value a) ≫ p.inclusion.hom.hom) * r.simpleLift a),
      adjoint G k v z.vector = z.vector + e :=
  eliminate a z _ (root_common r a hc (z.value a)) e he

end Langlands.Endoscopy.Weighted.KostantTransition
