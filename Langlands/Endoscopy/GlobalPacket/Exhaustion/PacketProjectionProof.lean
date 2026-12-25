import Langlands.Endoscopy.GlobalPacket.Exhaustion.PacketProjection
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Restricted tensor expansion and projection by character orthogonality -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Packet

universe u v w r g d

private theorem copies {I : Type*} (C : Type*) [Fintype C] (f : I → ℂ) {z : ℂ} (h : HasSum f z) :
    HasSum (fun p : C × I => f p.2) ((Fintype.card C : ℂ) * z) := by
  have hs : Summable (fun p : C × I => f p.2) := by
    apply Summable.of_norm
    exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2
      ⟨fun _ => h.summable.norm, (hasSum_fintype _).summable⟩
  rw [hs.hasSum_iff, hs.tsum_prod]
  simp [h.tsum_eq, tsum_fintype]

private theorem project {I : Type*} {G : Type*} [AddCommGroup G] [Fintype G]
    (χ : I → AddChar G ℂ) (ε : AddChar G ℂ) (C : Type*) [Fintype C] (T : I → ℂ) (Z : G → ℂ)
    (h : ∀ s, HasSum (fun i => χ i s * T i) (Z s)) :
    HasSum (fun a : C × {i // χ i = ε} => T a.2.val) (projectedTrace C ε Z) := by
  classical
  unfold projectedTrace
  apply copies C (T ∘ (Subtype.val : {i // χ i = ε} → I))
  apply (hasSum_subtype_iff_indicator (s := {i | χ i = ε}) (f := T)).mpr
  have hs := hasSum_sum (s := Finset.univ) (fun (s : G) _ => (h s).mul_left (ε (-s)))
  refine (hs.mul_left (Fintype.card G : ℂ)⁻¹).congr_fun ?_
  intro i
  have he (s : G) : ε (-s) * (χ i s * T i) = (χ i - ε) s * T i := by
    rw [AddChar.sub_apply, mul_assoc, mul_left_comm]
  simp_rw [he]
  rw [← Finset.sum_mul, AddChar.sum_eq_ite, Set.indicator_apply]
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Set.mem_ofPred_eq, sub_eq_zero]
  split <;> simp [hn]

private theorem restricted_expansion {V : Type u} {B : V → Type v} [∀ v, AddCommGroup (B v)]
    {Irr : V → Type w} (P : ∀ v, PairedPacket.{w,v,r} (Irr v) (B v)) (U : ∀ v, Set (P v).Occ)
    {G : Type g} [AddCommGroup G] (loc : ∀ v, G →+ B v) (S : Finset V)
    (L : ∀ v, (P v).Occ → ℂ) (T : RestrictedOccurrences (P := P) U → ℂ)
    (hu : ∀ v, v ∉ S → ∃! i, i ∈ U v)
    (hp : ∀ v, v ∉ S → ∀ i ∈ U v, (P v).pairing i = 1)
    (ht : ∀ π, (∀ v, v ∉ S → π.val.occ v ∈ U v) → T π = ∏ v ∈ S, L v (π.val.occ v))
    (hz : ∀ π, (∃ v, v ∉ S ∧ π.val.occ v ∉ U v) → T π = 0) (s : G) :
    HasSum (fun π => π.val.pairing loc s * T π)
      (∏ v ∈ S, ∑ i : (P v).Occ, (P v).pairing i (loc v s) * L v i) := by
  classical
  let D := ∀ v : ↥S, (P v.val).Occ
  let ext (a : D) (v : V) : (P v).Occ :=
    if h : v ∈ S then a ⟨v,h⟩ else (hu v h).choose
  have inside (a : D) (v : ↥S) : ext a v.val = a v := dite_eq_left v.property
  have outside (a : D) (v : V) (h : v ∉ S) : ext a v ∈ U v := by
    rw [show ext a v = (hu v h).choose from dite_eq_right h]
    exact (hu v h).choose_spec.1
  have finite (a : D) : {v | (P v).pairing (ext a v) ≠ 1}.Finite := by
    refine S.finite_toSet.subset fun v hv => ?_
    by_contra h
    exact hv (hp _ h _ (outside a v h))
  let liftOcc (a : D) : RestrictedOccurrences (P := P) U :=
    ⟨⟨ext a, finite a⟩, S.finite_toSet.subset fun v hv => by
      by_contra h
      exact hv (outside a v h)⟩
  have inj : Function.Injective liftOcc := by
    intro a b hab
    funext v
    rw [← inside a v, ← inside b v]
    exact congrArg (fun p : RestrictedOccurrences (P := P) U => p.val.occ v.val) hab
  have van (π : RestrictedOccurrences (P := P) U) (hπ : π ∉ Set.range liftOcc) :
      π.val.pairing loc s * T π = 0 := by
    rw [hz π, mul_zero]
    by_contra! h
    let a : D := fun v => π.val.occ v.val
    apply hπ
    refine ⟨a, Subtype.ext ?_⟩
    suffices eq : ext a = π.val.occ by
      change Restricted.mk (ext a) _ = π.val
      cases π with
      | mk p _ => cases p; congr
    funext v
    by_cases hv : v ∈ S
    · exact inside a ⟨v,hv⟩
    · exact (hu v hv).unique (outside a v hv) (h v hv)
  rw [← inj.hasSum_iff van]
  let F := fun v (i : (P v).Occ) => (P v).pairing i (loc v s) * L v i
  have eprod (f : V → ℂ) : (∏ v ∈ S, f v) = ∏ v : ↥S, f v.val :=
    (Finset.prod_coe_sort S f).symm
  rw [eprod, Fintype.prod_sum (fun v : ↥S => F v.val)]
  refine (hasSum_fintype _).congr_fun ?_
  intro a
  change (liftOcc a).val.pairing loc s * T (liftOcc a) = _
  rw [ht _ (outside a), Restricted.pairing_eq_prod _ loc S (fun v h => hp _ h _ (outside a v h)),
    AddChar.prod_apply, ← Finset.prod_mul_distrib, eprod]
  apply Finset.prod_congr rfl
  intro v _
  exact congrArg (F v.val) (inside a v)

theorem packetProjection : PacketProjectionStatement.{u,v,w,r,g,d} := by
  intro V B _ Irr P U G _ _ loc ε C _ S L T hu hp ht hz Z
  have h := restricted_expansion P U loc S L T hu hp ht hz
  exact ⟨h, project (fun π : RestrictedOccurrences (P := P) U => π.val.pairing loc) ε C T Z h⟩

end Langlands.Endoscopy.GlobalPacket.Exhaustion
