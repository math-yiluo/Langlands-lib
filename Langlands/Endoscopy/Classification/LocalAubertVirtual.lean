import Langlands.Endoscopy.Classification.LocalAubertSign
import Langlands.Endoscopy.Outer.CosetTraceProof
import Langlands.Endoscopy.TwistedAubert.TerminalSign
import Mathlib.Algebra.Order.BigOperators.Group.Multiset

/-! # Local virtual characters from component resolutions -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet TwistedAubert MeasureTheory HarmonicAnalysis BaseChange
universe u v w i g r o l d

namespace LocalGroup
variable (L : LocalGroup.{g}) (π : LocalGroup.Irr.{g,r} L) (t : L.X) (β : ℂ)

/-- A resolution of the whole restriction with the operator for a specified coset.
The sign test uses lifts of translates of one vector by coset representatives. -/
structure ComponentResolution where
  C : TraceDiagram.{g,d} L.identity.toSubgroup
  m : ℕ
  q : (C.ρ m).IntertwiningMap ((L.model π).representation.comp L.identity.toSubgroup.subtype)
  resolves : C.Resolves m q
  act : L.identity.toSubgroup → L.identity.toSubgroup
  conjugates : ∀ h : L.identity.toSubgroup, t * h.val = (act h).val * t
  twisted : ∀ h v, C.op m (C.ρ m h v) = C.ρ m (act h) (C.op m v)
  detects : ∃ y : L.model π, y ≠ 0 ∧ ∃ R : Set L.X,
    (∀ g, ∃ h : L.identity.toSubgroup, ∃ s ∈ R, h.val * s = g) ∧
    ∀ s ∈ R, ∃ v, q v = (L.model π).representation s y ∧
      q (C.op m v) = ((-1 : ℂ)^m * β) • (L.model π).representation t (q v)

namespace ComponentResolution
variable {L π t β} (Z : ComponentResolution.{g,r,d} L π t β)

/-- Agreement on a generating orbit suffices, even for a reducible restriction. -/
theorem on_quotient (w : Z.C.V Z.m) :
    Z.q (Z.C.op Z.m w) = ((-1 : ℂ)^Z.m * β) • (L.model π).representation t (Z.q w) := by
  let ρ := (L.model π).representation
  let a := (-1 : ℂ)^Z.m * β
  let S : Subrepresentation ρ := {
    toSubmodule := {
      carrier := {y | ∀ g : L.X, ∃ v, Z.q v = ρ g y ∧ Z.q (Z.C.op Z.m v) = a • ρ t (ρ g y)}
      zero_mem' := fun g => ⟨0, by simp, by simp⟩
      add_mem' := by
        rintro y z hy hz g
        obtain ⟨v,hv,ev⟩ := hy g
        obtain ⟨w,hw,ew⟩ := hz g
        exact ⟨v+w, by rw [map_add, hv, hw, map_add],
          by rw [map_add, map_add, ev, ew, map_add, map_add, smul_add]⟩
      smul_mem' := by
        rintro c y hy g
        obtain ⟨v,hv,ev⟩ := hy g
        exact ⟨c • v, by rw [map_smul, hv, map_smul],
          by rw [map_smul, map_smul, ev, map_smul, map_smul, smul_comm]⟩
    }
    apply_mem_toSubmodule := by
      intro k y hy g
      simpa only [map_mul, Module.End.mul_apply] using hy (g*k)
  }
  have : ρ.IsIrreducible := π.val.exists_eq.choose_spec.choose
  have hs : S = ⊤ := by
    rcases eq_bot_or_eq_top S with h | h
    · obtain ⟨y,hy,R,hR,hr⟩ := Z.detects
      have hmem : y ∈ S := by
        intro g
        obtain ⟨k,s,hs,rfl⟩ := hR g
        obtain ⟨v,hv,ev⟩ := hr s hs
        have hq (w : Z.C.V Z.m) : Z.q (Z.C.ρ Z.m k w) = ρ k.val (Z.q w) :=
          Z.q.isIntertwining _ _ k w
        refine ⟨Z.C.ρ Z.m k v, by rw [hq,hv,map_mul]; rfl, ?_⟩
        have hq' : Z.q (Z.C.ρ Z.m (Z.act k) (Z.C.op Z.m v)) =
            ρ (Z.act k).val (Z.q (Z.C.op Z.m v)) := Z.q.isIntertwining _ _ _ _
        rw [Z.twisted, hq', ev, map_smul, hv]
        change a • ρ (Z.act k).val (ρ t (ρ s y)) = a • ρ t (ρ (k.val * s) y)
        rw [← Module.End.mul_apply, ← map_mul, ← Z.conjugates, map_mul, map_mul,
          Module.End.mul_apply, Module.End.mul_apply]
      rw [h] at hmem
      exact (hy hmem).elim
    · exact h
  have hw : Z.q w ∈ S := by rw [hs]; trivial
  obtain ⟨v, hv, ev⟩ := hw 1
  rw [map_one, Module.End.one_apply] at hv ev
  exact (Z.C.op_quotient Z.m Z.q Z.resolves hv.symm).trans ev

/-- Alternating trace on the identity subgroup, with the full Haar measure restricted. -/
def euler (f : SchwartzBruhat L.identity.toSubgroup) : ℂ :=
  let H := L.identity.toSubgroup
  let ν := L.haar.comap ((↑) : H → L.X)
  letI : LocallyCompactSpace H := L.identity.isOpen.locallyCompactSpace
  haveI : ν.IsHaarMeasure := isHaarMeasure_comap_subtypeVal H L.identity.isOpen L.haar
  Z.C.alternating ν Z.m f

theorem euler_eq (f : SchwartzBruhat L.identity.toSubgroup) :
    Z.euler f = β * L.theta π (Outer.outerTest L t f) := by
  let H := L.identity.toSubgroup
  let ν := L.haar.comap ((↑) : H → L.X)
  let _ : LocallyCompactSpace H := L.identity.isOpen.locallyCompactSpace
  have : ν.IsHaarMeasure := isHaarMeasure_comap_subtypeVal H L.identity.isOpen L.haar
  let ρ := (L.model π).representation
  have ha : IsAdmissible (ρ.comp H.subtype) :=
    Renard.CompactRepresentation.isAdmissible_restrict_openSubgroup (L.model π) π.property L.identity
  have hc := Tempered.cosetRestriction H L.identity.isOpen L.haar ν rfl ρ π.property ha t 1 f
  rw [twistedDistribution_one] at hc
  change Z.C.alternating ν Z.m f = β * Character.distribution L.haar ρ π.property _
  rw [hc]
  change _ = β * twistedDistribution ν (ρ.comp H.subtype) ha (ρ t) f
  rw [Z.C.alternating_eq ν Z.m ha Z.q Z.resolves (((-1 : ℂ)^Z.m * β) • ρ t)
      Z.on_quotient, twistedDistribution_smul, LinearMap.smul_apply, smul_eq_mul,
      ← mul_assoc, ← mul_assoc, ← mul_pow]
  simp

end ComponentResolution
end LocalGroup

namespace PacketTable.AubertFamily
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {n : ℕ} (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n)

/-- The virtual value in each component chart is the Euler trace of a resolution
of the restricted dual, with the prescribed action on its terminal quotient. -/
def Resolved : Prop :=
  ∀ (e : U.Entry) (s : A (B.P e.key).I),
    let L := B.group e.key
    let y := U.J.dual _ (e.row.swap.old.label e.index)
    ∃ t : L.X, ((B.C.kind (B.P e.key).group = .evenO ∧
            s ∉ (B.P e.key).family.plus ∧ t ∉ L.identity) ∨
        ((B.C.kind (B.P e.key).group ≠ .evenO ∨ s ∈ (B.P e.key).family.plus) ∧ t = 1)) ∧
      ∃ Z : LocalGroup.ComponentResolution.{g,r,d} L y t e.sign, ∀ φ,
        U.J.virtual (B.P e.key) s (e.row.swap.old.label e.index) (Outer.outerTest L t φ) =
          Z.euler φ

private theorem outer_degree (x : Key K) {s : A (B.P x).I} (hs : s ∉ (B.P x).family.plus) :
    0 < x.G.degree := by
  have h : Nonempty (B.P x).I := by
    by_contra he
    have hz : s = 0 := funext fun j => (he ⟨j⟩).elim
    exact hs (hz.symm ▸ (B.P x).family.plus.zero_mem)
  obtain ⟨j⟩ := h
  have hj : (B.P x).block j ∈ (B.P x).blocks :=
    Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
      (Multiset.mem_map_of_mem _ (by simp)))))
  rw [← B.degree x]
  exact lt_of_lt_of_le (show 0 < B.C.dim ((B.P x).block j) from
    Nat.mul_pos (B.C.lPos _) (B.C.arthurPos _))
    (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hj))

private theorem identity_test (L : LocalGroup.{g}) (f : SchwartzBruhat L.X)
    (hf : ∀ y, y ∉ L.identity → f y = 0) :
    ∃ φ, Outer.outerTest L 1 φ = f := by
  let H := L.identity.toSubgroup
  have ho : IsOpen (H : Set L.X) := L.identity.isOpen
  let φ := SchwartzBruhat.restrictClosed (H.isClosed_of_isOpen ho) f
  refine ⟨φ, ?_⟩
  apply Hecke.TestFunction.ext
  intro y
  change SchwartzBruhat.extendZero ho φ ((1 : L.X)⁻¹ * y) = f y
  rw [inv_one, one_mul]
  by_cases hy : y ∈ (H : Set L.X)
  · exact SchwartzBruhat.extendZero_apply_of_mem ho φ hy
  · rw [SchwartzBruhat.extendZero_apply_of_not_mem ho φ hy, hf y hy]

/-- Recover the signed dual character on every supported test. -/
theorem Resolved.virtual {U : B.AubertFamily.{u,v,w,i,g,r,o,l} n}
    (hU : Resolved.{u,v,w,i,g,r,o,l,d} U) : U.Virtual := by
  intro x h c s j f hf
  obtain ⟨t, ht, Z, hZ⟩ := hU ⟨x, h, c, j⟩ s
  have hchart : ∃ φ, Outer.outerTest (B.group x) t φ = f := by
    rcases ht with ⟨hk, hs, ht⟩ | ⟨hs, rfl⟩
    · exact (((Outer.outerCosetTrace B x s t hk (outer_degree x hs) hs ht).1 f).mp hf).exists
    · apply identity_test
      intro y hy
      by_cases hk : B.C.kind (B.P x).group = .evenO
      · exact (hf hk).1 (hs.resolve_left (not_not.mpr hk)) y hy
      · exact (hy (B.Y.connected _ hk y)).elim
  obtain ⟨φ, rfl⟩ := hchart
  exact (hZ φ).trans (Z.euler_eq φ)

end PacketTable.AubertFamily
end Langlands.Endoscopy.Classification
