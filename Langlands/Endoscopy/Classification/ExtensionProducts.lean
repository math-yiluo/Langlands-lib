import Langlands.Endoscopy.Classification.ProductSupport
import Langlands.Endoscopy.Tempered.ResidualSpectrumProof

/-! # Ordinary rows with all distinguished extensions -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.DiscreteSamples.ProductData
open GlobalPacket Packet Provisional
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u v w i g r o a b c d j h l t p m n

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {X : B.Transfers.{u,v,w,i,g,r,o,a}} {C : X.DiscreteSamples.{u,v,w,i,g,r,o,a,b,c,d} x}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places}
    (P : C.ProductData.{u,v,w,i,g,r,o,a,b,c,d,0,j,h,l,t,p} T)

/-- Within each class of rows above one supplementary tuple, enumerate
full labels once, with the same weight and auxiliary label. Require all
full labels with the same restriction when the original row has positive weight. -/
structure ExtensionRows where
  fibre : Setoid P.J
  weight : ∀ k k', fibre.r k k' → P.rows.weight k = P.rows.weight k'
  aux : ∀ k k', fibre.r k k' → P.rows.aux k = P.rows.aux k'
  labels : ∀ k k', fibre.r k k' → P.A k = P.A k'
  unique : ∀ k k', fibre.r k k' → P.rows.localLabel k = P.rows.localLabel k' → k = k'
  complete : ∀ k, P.rows.weight k ≠ 0 → ∀ π : T.Members,
    (∀ v, (T.aux v).packet.label (π v) = P.A k v) → ∀ ρ : (B.group x).Irr.{g,r},
    Nonempty (Representation.Equiv
      (((B.group x).model ρ).representation.comp (B.group x).identity.toSubgroup.subtype)
      (((B.group x).model (P.rows.localLabel k)).representation.comp
        (B.group x).identity.toSubgroup.subtype)) →
    ∃ k', fibre.r k k' ∧ P.rows.localLabel k' = ρ

variable {P}

private theorem spectrum_twist (he : x.G.kind = .evenO) (hr : (B.group x).haar.Regular)
    (hp : 0 < x.G.degree) :
    ∃ δ : B.S.DetTwist (B.P x).group, ∀ π : (B.group x).Irr.{g,r},
      Nonempty (Representation.Equiv
        (((B.group x).model (δ.twist π)).representation.comp (B.group x).identity.toSubgroup.subtype)
        (((B.group x).model π).representation.comp (B.group x).identity.toSubgroup.subtype)) := by
  let L := B.group x
  let N := L.identity.toSubgroup
  have hi : N.index = 2 := by
    rw [← B.group_eq x] at hp
    have h := B.components (B.P x).group hp
    rw [B.kind, B.group_eq, he] at h
    exact h
  let χ : L.X →* ℂˣ := {
    toFun := fun y => if y ∈ N then 1 else -1
    map_one' := by simp
    map_mul' := by
      intro y z
      have h : y * z ∈ N ↔ (y ∈ N ↔ z ∈ N) := Subgroup.mul_mem_iff_of_index_two hi
      by_cases hy : y ∈ N <;> by_cases hz : z ∈ N <;> simp [h, hy, hz] }
  have hχ (y : L.X) : (χ y : ℂ) = if y ∈ L.identity then 1 else -1 := by
    change ((if y ∈ N then 1 else -1 : ℂˣ) : ℂ) = if y ∈ N then 1 else -1
    split <;> simp
  obtain ⟨δ,hδ⟩ := (Tempered.residualSpectrum B x hr).2.2 χ hχ
  refine ⟨δ,fun π => ?_⟩
  obtain ⟨e⟩ := hδ π
  refine ⟨Representation.Equiv.mk e.toLinearEquiv ?_⟩
  intro y
  apply LinearMap.ext
  intro v
  have h : e ((L.model (δ.twist π)).representation y v) =
      (χ y : ℂ) • (L.model π).representation y (e v) :=
    LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' y.val) v
  rw [hχ, ite_eq_left (show y.val ∈ L.identity from y.property), one_smul] at h
  exact h

namespace ExtensionRows
variable (R : P.ExtensionRows)
include R

theorem permutation (H : P.Connected) (he : x.G.kind = .evenO) (hr : (B.group x).haar.Regular) :
    ∃ (δ : B.S.DetTwist (B.P x).group) (σ : Equiv.Perm P.J),
      Function.Involutive σ ∧ ∀ k, R.fibre.r k (σ k) ∧
        (P.rows.weight k ≠ 0 → P.rows.localLabel (σ k) = δ.twist (P.rows.localLabel k)) := by
  have hp : 0 < x.G.degree := by
    rw [← P.assembly.degree]
    change 0 < ∑ b ∈ D.blocks.support, b.degree
    exact Finset.sum_pos (fun b _ => Nat.mul_pos b.m.property b.n.property) D.blocks.nonempty
  obtain ⟨δ,hδ⟩ := spectrum_twist he hr hp
  have h (k : P.J) : ∃ k', R.fibre.r k k' ∧
      P.rows.localLabel k' = (if P.rows.weight k = 0 then P.rows.localLabel k
        else δ.twist (P.rows.localLabel k)) := by
    split
    · exact ⟨k,R.fibre.refl k,rfl⟩
    · next hk =>
      exact R.complete k hk (H.members δ k hk) ((H.members_iff δ k hk _).mp rfl) _ (hδ _)
  choose σ hσ hπ using h
  have inv : Function.Involutive σ := by
    intro k
    refine R.unique _ _ (R.fibre.symm (R.fibre.trans (hσ k) (hσ (σ k)))) ?_
    rw [hπ, ← R.weight k _ (hσ k), hπ k]
    split
    · rfl
    · exact δ.involutive _
  exact ⟨δ,⟨σ,σ,inv,inv⟩,inv,fun k => ⟨hσ k, fun hk => (hπ k).trans (ite_eq_right hk)⟩⟩

theorem outer_zero (H : P.Connected) (he : x.G.kind = .evenO) (hr : (B.group x).haar.Regular)
    (f : B.S.Test (B.P x).group) (hf : B.S.OnComponent 1 f) (t₀ : P.U.Tests) (w₀ : T.Tests) :
    P.spectral t₀ w₀ f = 0 := by
  obtain ⟨δ,σ,_,hσ⟩ := R.permutation H he hr
  let V := fun k => (P.rows.weight k : ℂ) * B.S.theta (B.P x).group (P.rows.localLabel k) f *
    P.U.trace (P.rows.aux k) t₀ * T.rowTrace (P.A k) w₀
  have h (k) : V (σ k) = -V k := by
    obtain ⟨hh,hl⟩ := hσ k
    unfold V
    rw [← R.weight k _ hh, ← R.aux k _ hh, ← R.labels k _ hh]
    by_cases hk : P.rows.weight k = 0
    · simp [hk]
    · rw [hl hk, δ.trace _ 1 _ hf, show parityCharacter 1 = -1 by simp [parityCharacter]]
      ring
  have ha : ∑ k, V k = -∑ k, V k := by
    calc
      _ = ∑ k, V (σ k) := (Equiv.sum_comp σ V).symm
      _ = _ := by simp only [h, Finset.sum_neg_distrib]
  exact (mul_eq_zero.mp (show (2 : ℂ) * ∑ k, V k = 0 by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact ha)).resolve_left two_ne_zero

/-- In the absence of odd blocks, the connected comparison suffices
for an enumeration with all distinguished lifts. -/
theorem projected (H : P.Connected) (he : x.G.kind = .evenO) (hr : (B.group x).haar.Regular)
    (even : ∀ i : D.blocks.Index, Even i.val.degree) : P.Projected := by
  intro t₀ w₀
  refine ⟨fun f hf => H f hf t₀ w₀, fun _ f hf => ?_⟩
  rw [ite_eq_right (show ¬∃ i : D.blocks.Index, Odd i.val.degree from
    fun ⟨i,hi⟩ => Nat.not_odd_iff_even.mpr (even i) hi)]
  exact R.outer_zero H he hr f hf t₀ w₀

end ExtensionRows
end Langlands.Endoscopy.Classification.PacketTable.Transfers.DiscreteSamples.ProductData
