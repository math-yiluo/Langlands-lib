import Langlands.Endoscopy.Generic.SplitTrace
import Langlands.Endoscopy.Generic.ConnectedDistribution
import Langlands.Endoscopy.Classification.GeneralStep
import Langlands.Endoscopy.ECR.SupportedBranching

/-! # Determinant fibres and the Arthur shift on connected tests -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Generic Packet ECR
open scoped Classical

universe u v w i g r o b j
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    {P : ECR.Parameter.{u,v,w,i} C} {R : S.PacketAt.{u,v,w,i,g,r,o} P}
    {H : Type b} [AddCommGroup H] {q : H →+ P.family.Full}
    {d : S.DetTwist P.group}

/-- One occurrence for each copy of a determinant orbit. The labels within
one fibre are distinct, though the same orbit can occur in several fibres. -/
structure OrbitFibres (R : S.PacketAt.{u,v,w,i,g,r,o} P) (d : S.DetTwist P.group)
    (q : H →+ P.family.Full) where
  presents : PresentsConnected P q
  I : Type o
  [finite : Fintype I]
  res : R.Occ → I
  rep : I → R.Occ
  section_rep : Function.RightInverse rep res
  injective : ∀ i, Function.Injective (fun j : {j // res j = i} => R.label j.val)
  orbit : ∀ j, R.label j = R.label (rep (res j)) ∨ R.label j = d.twist (R.label (rep (res j)))
  partner : ∀ i, ∃ j, res j = i ∧ R.label j = d.twist (R.label (rep i))
  pairing : ∀ j y, R.pairing j (q y) = R.pairing (rep (res j)) (q y)

attribute [instance] OrbitFibres.finite

namespace OrbitFibres
variable (F : OrbitFibres R d q)

/-- Descend the character to the connected component group. -/
def labels : ConnectedLabels.{u,v,w,i,g,r,o,o,b} R F.I where
  B := H
  q := q
  presents := F.presents
  ρ := F.res
  η i := (R.pairing (F.rep i)).compAddMonoidHom q
  pairing := F.pairing

abbrev Fibre (i : F.I) := {j // F.res j = i}

theorem orbit_at (i : F.I) (j : F.Fibre i) :
    R.label j.val = R.label (F.rep i) ∨ R.label j.val = d.twist (R.label (F.rep i)) := by
  simpa only [j.property] using F.orbit j.val

theorem closed (i : F.I) (j : F.Fibre i) :
    ∃ k : F.Fibre i, R.label k.val = d.twist (R.label j.val) := by
  rcases F.orbit_at i j with h | h
  · obtain ⟨k, hk, he⟩ := F.partner i
    exact ⟨⟨k, hk⟩, he.trans (congrArg d.twist h.symm)⟩
  · exact ⟨⟨F.rep i, F.section_rep i⟩, by rw [h, d.involutive]⟩

/-- A single full occurrence over a fixed label, two over an exchanged pair. -/
theorem card (i : F.I) : Fintype.card (F.Fibre i) =
    if d.twist (R.label (F.rep i)) = R.label (F.rep i) then 1 else 2 := by
  let c := R.label (F.rep i)
  let t : Finset (S.Irr P.group) := {c, d.twist c}
  let e : F.Fibre i → t := fun j => ⟨R.label j.val, by
    simpa only [t, c, Finset.mem_insert, Finset.mem_singleton] using F.orbit_at i j⟩
  have h : Function.Bijective e := by
    refine ⟨fun j k h => F.injective i (congrArg Subtype.val h), ?_⟩
    rintro ⟨a, ha⟩
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨⟨F.rep i, F.section_rep i⟩, rfl⟩
    · obtain ⟨j, hj, he⟩ := F.partner i
      exact ⟨⟨j, hj⟩, Subtype.ext he⟩
  rw [Fintype.card_congr (Equiv.ofBijective e h), Fintype.card_coe]
  split_ifs with hfix
  · simp [t, c, hfix]
  · simp [t, c, Ne.symm hfix]

/-- On connected tests the trace of each full label in the fibre is the same.
The contribution of the orbit is its fibre size times that trace divided by two. -/
theorem traceWeight (he : C.kind P.group = .evenO)
    (f : S.ConnectedTest P.group) (θ : F.I → ℂ) (h : RestrictsAt R F.res f θ)
    (i : F.I) (j : F.Fibre i) :
    (Fintype.card (F.Fibre i) : ℂ) * S.theta P.group (R.label j.val) f.val = 2 * θ i := by
  have hc : S.OnComponent 0 f.val := by
    intro x hx
    exact f.property x (fun h => hx (by simp [Spectrum.component, h]))
  have ht (k : F.Fibre i) :
      S.theta P.group (R.label k.val) f.val = S.theta P.group (R.label (F.rep i)) f.val := by
    rcases F.orbit_at i k with e | e
    · rw [e]
    · rw [e, d.trace _ _ f.val hc, AddChar.map_zero_eq_one, one_mul]
  have hi := h i
  rw [he] at hi
  simp only [Kind.index, Nat.cast_ofNat] at hi
  rw [← hi, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun k _ => (ht j).trans (ht k).symm

/-- Choose one side of each two-label orbit, keeping every copy of that side.
The permutation lifting the twist need not be an involution. -/
def ofAction (he : C.kind P.group = .evenO) (hq : PresentsConnected P q)
    (a : d.PacketAction R) : OrbitFibres R d q := by
  let : LinearOrder (S.Irr P.group) := IsWellOrder.linearOrder WellOrderingRel
  let keep (j : R.Occ) := R.label j ≤ d.twist (R.label j)
  have next (j : R.Occ) (h : ¬keep j) : keep (a.perm j) := by
    unfold keep
    rw [a.label, d.involutive]
    exact le_of_not_ge h
  let ρ : R.Occ → {j // keep j} := fun j =>
    if h : keep j then ⟨j, h⟩ else ⟨a.perm j, next j h⟩
  have yes (j : R.Occ) (h : keep j) : (ρ j).val = j := by simp [ρ, h]
  have no (j : R.Occ) (h : ¬keep j) : (ρ j).val = a.perm j := by simp [ρ, h]
  have sec (i : {j // keep j}) : ρ i.val = i := Subtype.ext (yes i i.property)
  refine { presents := hq, I := {j // keep j}, res := ρ, rep := Subtype.val,
           section_rep := sec, injective := ?_, orbit := ?_, partner := ?_, pairing := ?_ }
  · intro i j k h
    change R.label j.val = R.label k.val at h
    have hρ := congrArg Subtype.val (j.property.trans k.property.symm)
    have hk : keep j.val ↔ keep k.val := by simp only [keep, h]
    apply Subtype.ext
    by_cases hj : keep j.val
    · rwa [yes _ hj, yes _ (hk.mp hj)] at hρ
    · rw [no _ hj, no _ (mt hk.mpr hj)] at hρ
      exact a.perm.injective hρ
  · intro j
    by_cases h : keep j
    · exact Or.inl (congrArg R.label (yes j h).symm)
    · right
      rw [no j h, a.label, d.involutive]
  · intro i
    by_cases hf : R.label i.val = d.twist (R.label i.val)
    · exact ⟨i.val, sec i, hf⟩
    let k := a.perm.symm i.val
    have ek : a.perm k = i.val := a.perm.apply_symm_apply _
    have lk : R.label k = d.twist (R.label i.val) := by
      rw [← ek, a.label, d.involutive]
    have nk : ¬keep k := by
      unfold keep
      rw [lk, d.involutive]
      exact fun h => hf (le_antisymm i.property h)
    exact ⟨k, Subtype.ext ((no k nk).trans ek), lk⟩
  · intro j y
    by_cases h : keep j
    · rw [yes j h]
    · obtain ⟨s, hs, hy⟩ := (hq.2 (q y)).mp ⟨y, rfl⟩
      have hd : P.family.det s = 0 := hs (.inr he)
      rw [no j h, ← hy, a.weight, hd, AddChar.map_zero_eq_one, one_mul]

end OrbitFibres

/-- The Arthur class has a unique connected lift. -/
theorem arthurLift (hq : PresentsConnected P q) :
    ∃! z, q z = P.family.centralRelations.mkQ P.sArthur := by
  obtain ⟨z, hz⟩ := (hq.2 _).mpr ⟨P.sArthur, fun _ => P.det_sArthur, rfl⟩
  exact ⟨z, hz, fun _ h => hq.1 (h.trans hz.symm)⟩

/-- The restricted trace with the full Arthur shift, including for parameters
whose Arthur element is nontrivial in the connected quotient. -/
theorem shiftedTrace {I : Type j} [Fintype I] (L : ConnectedLabels.{u,v,w,i,g,r,o,j,b} R I)
    (s : A P.I) (x z : L.B) (hx : P.family.centralRelations.mkQ s = L.q x)
    (hz : L.q z = P.family.centralRelations.mkQ P.sArthur)
    (f : S.ConnectedTest P.group) (θ : I → ℂ) (hres : L.Reads f θ) :
    S.distribution P R s f.val = ∑ a, L.η a (x + z) * θ a := by
  have hindex : ((C.kind P.group).index : ℂ) ≠ 0 := by
    cases C.kind P.group <;> norm_num [ECR.Kind.index]
  rw [Spectrum.distribution, map_add, hx, ← hz, ← map_add, inv_mul_eq_iff_eq_mul₀ hindex,
    ← Fintype.sum_fiberwise L.ρ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_left_comm _ (L.η a (x + z)), ← hres a, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [L.pairing, j.property]

end Langlands.Endoscopy.Classification.PacketTable
