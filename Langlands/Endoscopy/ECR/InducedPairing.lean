import Langlands.Endoscopy.Packet.Branching
import Langlands.Endoscopy.ECR.PacketOrthogonality

/-! # Packet pairings from the commutant of tempered induction -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Packet Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter.LocalKind
open scoped Classical
universe v r
variable {M G B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (P : PairedPacket G C) (q : B →+ C) (ξ : AddChar B ℂ) (S : P.Occ → Prop)

/-- A single induced representation. `S` records its constituents in the
ambient packet. The operators indexed by the R-group are independent, and
their scalar multiples in the packet action span the constituent projections. -/
structure InducedRows where
  V : Type v
  [add : AddCommGroup V]
  [module : Module ℂ V]
  R : Type r
  [group : AddCommGroup R]
  [finite : Fintype R]
  quotient : C →+ R
  kernel : ∀ c, quotient c = 0 → ∃ b, q b = c
  op : R → Module.End ℂ V
  independent : LinearIndependent ℂ op
  factor : C → ℂ
  compatible : ∀ b, factor (q b) = ξ b
  summand : {j // S j} → Submodule ℂ V
  total : ⨆ j, summand j = ⊤
  nonzero : ∀ j, ∃ x ∈ summand j, x ≠ 0
  scalar : ∀ c j, ∀ x ∈ summand j, factor c • op (quotient c) x = P.pairing j.val c • x
  project : ∀ j, ∃ T ∈ Submodule.span ℂ (Set.range fun c => factor c • op (quotient c)),
    (∀ x ∈ summand j, T x = x) ∧ ∀ k, k ≠ j → ∀ x ∈ summand k, T x = 0

attribute [instance] InducedRows.add InducedRows.module InducedRows.group InducedRows.finite

namespace InducedRows
variable {P q ξ S} (D : InducedRows.{v,r} P q ξ S)

def action (c : C) : Module.End ℂ D.V := D.factor c • D.op (D.quotient c)

/-- On two summands with the same pairing all operators in the span
necessarily have a common eigenvalue. -/
theorem common (j k : {i // S i}) (he : P.pairing j.val = P.pairing k.val)
    (T : Module.End ℂ D.V) (hT : T ∈ Submodule.span ℂ (Set.range D.action)) :
    ∃ z : ℂ, (∀ x ∈ D.summand j, T x = z • x) ∧ ∀ y ∈ D.summand k, T y = z • y := by
  induction hT using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨c, rfl⟩ := hA
    refine ⟨P.pairing j.val c, D.scalar c j, ?_⟩
    rw [he]
    exact D.scalar c k
  | zero => exact ⟨0, by simp⟩
  | add A B _ _ ha hb =>
    obtain ⟨a, haj, hak⟩ := ha
    obtain ⟨b, hbj, hbk⟩ := hb
    exact ⟨a+b, fun x hx => by rw [LinearMap.add_apply, haj x hx, hbj x hx, add_smul],
      fun y hy => by rw [LinearMap.add_apply, hak y hy, hbk y hy, add_smul]⟩
  | smul a A _ ha =>
    obtain ⟨b, hbj, hbk⟩ := ha
    exact ⟨a*b, fun x hx => by rw [LinearMap.smul_apply, hbj x hx, mul_smul],
      fun y hy => by rw [LinearMap.smul_apply, hbk y hy, mul_smul]⟩

include D in
theorem injective : Function.Injective (fun j : {i // S i} => P.pairing j.val) := by
  intro j k he
  by_contra hne
  obtain ⟨T, hT, hj, hk⟩ := D.project j
  obtain ⟨z, hzj, hzk⟩ := D.common j k he T hT
  obtain ⟨x, hx, hnx⟩ := D.nonzero j
  obtain ⟨y, hy, hny⟩ := D.nonzero k
  have hz := (smul_eq_zero.mp ((hzk y hy).symm.trans (hk k (Ne.symm hne) y hy))).resolve_right hny
  exact hnx (by rw [← hj x hx, hzj x hx, hz, zero_smul])

variable [Fintype C]

/-- The Fourier operator of an extension of the Levi character cannot vanish.
Its coefficient at the identity of the R-group is the size of the kernel. -/
theorem fourier_ne (χ : AddChar C ℂ) (hc : ∀ b, χ (q b) = ξ b) :
    ∑ c, χ (-c) • D.action c ≠ 0 := by
  let a (t : D.R) : ℂ := ∑ c with D.quotient c = t, χ (-c) * D.factor c
  have he : ∑ t, a t • D.op t = ∑ c, χ (-c) • D.action c := by
    rw [← Finset.sum_fiberwise Finset.univ D.quotient (fun c => χ (-c) • D.action c)]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold a
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun c h => ?_
    rw [action, (Finset.mem_filter.mp h).2, mul_smul]
  intro h
  have ha := Fintype.linearIndependent_iff.mp D.independent a (he.trans h) 0
  let s := Finset.univ.filter fun c => D.quotient c = 0
  have hu : a 0 = ∑ _c ∈ s, (1 : ℂ) := by
    refine Finset.sum_congr rfl fun c h => ?_
    obtain ⟨b, rfl⟩ := D.kernel c (Finset.mem_filter.mp h).2
    rw [D.compatible, ← hc, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have hp : 0 < s.card := Finset.card_pos.mpr ⟨0, by simp [s]⟩
  rw [hu, Finset.sum_const, nsmul_eq_mul, mul_one] at ha
  exact (Nat.cast_ne_zero.mpr hp.ne') ha

include D in
theorem realizes (χ : AddChar C ℂ) (hc : ∀ b, χ (q b) = ξ b) :
    ∃! j : {i // S i}, P.pairing j.val = χ := by
  apply D.injective.existsUnique_iff_exists.mpr
  by_contra! hn
  apply D.fourier_ne χ hc
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← D.total]
  refine iSup_le fun j x hx => LinearMap.mem_ker.mpr ?_
  rw [LinearMap.sum_apply]
  have he (c : C) : (χ (-c) • D.action c) x = (P.pairing j.val - χ) c • x := by
    rw [action, LinearMap.smul_apply, LinearMap.smul_apply, D.scalar c j x hx, smul_smul,
      AddChar.sub_apply, mul_comm (χ (-c))]
  simp only [he, ← Finset.sum_smul, AddChar.sum_eq_ite, sub_eq_zero, ite_eq_right (hn j), zero_smul]

end InducedRows

variable {P q} {L : PairedPacket M B} {I : M → G →₀ ℂ} [Finite B] [Finite C]

/-- Assemble the fibres over the Levi packet by the branching identity. -/
theorem pairing_of_induction (h : L.Branching P q I) (hl : Function.Bijective L.pairing)
    (hp : P.MultiplicityFree)
    (D : ∀ i, Nonempty (InducedRows.{v,r} P q (L.pairing i)
      (fun j => I (L.label i) (P.label j) ≠ 0))) : Function.Bijective P.pairing := by
  let := Fintype.ofFinite C
  apply (Function.bijective_iff_existsUnique _).mpr
  intro χ
  obtain ⟨i, hi⟩ := hl.surjective (χ.compAddMonoidHom q)
  have hc (b) : χ (q b) = L.pairing i b := DFunLike.congr_fun hi.symm b
  obtain ⟨A⟩ := D i
  obtain ⟨j, hj, hu⟩ := A.realizes χ hc
  refine ⟨j.val, hj, fun k hk => ?_⟩
  have hm := (h.occurs_iff hl.injective hp i k).mpr (by rw [hk]; exact hc)
  exact congrArg Subtype.val (hu ⟨k, hm⟩ hk)

variable {W : Type*} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

/-- Use the same packet table for both entries. -/
theorem table_pairing_of_induction (T : PacketTable K) {x y : Key K}
    {q : (T.P y).family.Full →+ (T.P x).family.Full}
    {I : (T.group y).Irr → (T.group x).Irr →₀ ℂ}
    (h : (T.packet y).Branching (T.packet x) q I) (hl : T.PairingBijection y)
    (hp : (T.packet x).MultiplicityFree)
    (D : ∀ i, Nonempty (InducedRows.{v,r} (T.packet x) q ((T.packet y).pairing i)
      (fun j => I ((T.packet y).label i) ((T.packet x).label j) ≠ 0))) :
    T.PairingBijection x := pairing_of_induction h hl hp D

end Langlands.Endoscopy.ECR
