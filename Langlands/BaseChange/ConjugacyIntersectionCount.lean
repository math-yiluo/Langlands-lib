import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Logic.Equiv.Sum
import Mathlib.SetTheory.Cardinal.Finite

namespace Langlands.BaseChange

universe u v

private theorem card_preimage_smul {G : Type u} [Group G] {X : Type v} [MulAction G X]
    (x : X) (s : Set X) (h : ∀ y ∈ s, ∃ a : G, a • x = y) :
    Nat.card {a : G // a • x ∈ s} = Nat.card s * Nat.card (MulAction.stabilizer G x) := by
  let project : {a : G // a • x ∈ s} → s := fun a => ⟨a.1 • x, a.2⟩
  let fiber (y : s) : {a // project a = y} ≃ MulAction.stabilizer G x := by
    let b := Classical.choose (h y y.2)
    have hb : b • x = y := Classical.choose_spec (h y y.2)
    refine ⟨fun a => ⟨b⁻¹ * a.1.1, ?_⟩, fun k => ?_, ?_, ?_⟩
    · have ha : a.1.1 • x = y := congrArg Subtype.val a.2
      rw [MulAction.mem_stabilizer_iff, mul_smul, ha, ← hb, inv_smul_smul]
    · have hk : (b * k.1) • x = y := by
        rw [mul_smul, MulAction.mem_stabilizer_iff.mp k.2, hb]
      exact ⟨⟨b * k.1, hk.symm ▸ y.2⟩, Subtype.ext hk⟩
    · intro a
      exact Subtype.ext (Subtype.ext (mul_inv_cancel_left b a.1.1))
    · intro k
      exact Subtype.ext (inv_mul_cancel_left b k.1)
  rw [← Nat.card_prod]
  exact Nat.card_congr ((Equiv.sigmaFiberEquiv project).symm.trans (Equiv.sigmaEquivProdOfEquiv fiber))

/-- In a transitive finite group action, count the elements conjugating `c`
into the stabilizer by their flag and by their resulting conjugate. -/
def ConjugacyIntersectionCountStatement : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] (X : Type v) [MulAction G X] (x : X) (c : G),
    (∀ y : X, ∃ a : G, a • x = y) →
    Nat.card (MulAction.fixedBy X c) * Nat.card (MulAction.stabilizer G x) =
      Nat.card {y : G // y ∈ MulAction.stabilizer G x ∧ IsConj c y} *
        Nat.card (Subgroup.centralizer ({c} : Set G))

/-- The two projections have fibers given by the stabilizer and the centralizer. -/
theorem conjugacyIntersectionCount : ConjugacyIntersectionCountStatement.{u, v} := by
  intro G _ _ X _ x c h
  let P := MulAction.stabilizer G x
  let s : Set G := {y | y ∈ P ∧ IsConj c y}
  have hflag := card_preimage_smul x (MulAction.fixedBy X c) (fun y _ => h y)
  have hconj := card_preimage_smul (G := ConjAct G) c s (fun y hy => by
    obtain ⟨a, ha⟩ := isConj_iff.mp hy.2
    exact ⟨ConjAct.toConjAct a, ha⟩)
  have hstabilizer :
      Nat.card (MulAction.stabilizer (ConjAct G) c) = Nat.card (Subgroup.centralizer {c}) := by
    apply Nat.card_congr
    refine Equiv.subtypeEquiv ConjAct.ofConjAct.toEquiv fun a => ?_
    rw [Subgroup.centralizer_eq_comap_stabilizer]
    change a ∈ MulAction.stabilizer (ConjAct G) c ↔
      ConjAct.toConjAct (ConjAct.ofConjAct a) ∈ MulAction.stabilizer (ConjAct G) c
    rw [ConjAct.toConjAct_ofConjAct]
  have hpreimage :
      Nat.card {a : G // a • x ∈ MulAction.fixedBy X c} =
        Nat.card {a : ConjAct G // a • c ∈ s} := by
    apply Nat.card_congr
    refine Equiv.subtypeEquiv ((Equiv.inv G).trans ConjAct.toConjAct.toEquiv) fun a => ?_
    change c • (a • x) = a • x ↔
      ConjAct.toConjAct a⁻¹ • c ∈ P ∧ IsConj c (ConjAct.toConjAct a⁻¹ • c)
    have ha : IsConj c (ConjAct.toConjAct a⁻¹ • c) := isConj_iff.mpr ⟨a⁻¹, rfl⟩
    rw [and_iff_left ha, ConjAct.toConjAct_inv_smul,
      MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]
  rw [hstabilizer] at hconj
  exact hflag.symm.trans (hpreimage.trans hconj)

end Langlands.BaseChange
