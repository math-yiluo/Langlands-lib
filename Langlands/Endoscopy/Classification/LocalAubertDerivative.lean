import Langlands.Endoscopy.Classification.LocalAubertSign
import Langlands.Endoscopy.Packet.BranchingFibers

/-! # Induction and derivative comparisons for the old packet occurrences -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.AubertFamily
namespace Entry
open Packet Packet.JordanOrder
open scoped Classical
universe u v w i g r o l
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {n : ℕ}
    {U : B.AubertFamily.{u,v,w,i,g,r,o,l} n} (e : U.Entry) (A : U.Bases)
    (keep : Finset (B.P e.key).I) (a : (B.P e.key).I → ℕ)

def jordan (j : (B.P e.key).I) : JordanEntry U.R.Class :=
  ⟨e.base A j, a j, e.value j⟩

/-- A change of parameter within the same bounded family. The target keeps
precisely the indicated good blocks, with the stated lengths and bases. -/
structure Change where
  key : Key K
  bound : key.G.degree ≤ n
  co : key.G.CoTempered key.ψ
  good : (B.P key).bad = 0
  f : (B.P key).I ↪ (B.P e.key).I
  covers : Finset.univ.map f = keep
  base : ∀ j, (A key bound co).base j = e.base A (f j)
  length : ∀ j, B.C.arthurDim ((B.P key).block j) = a (f j)

/-- An occurrence with the retained Jordan data and a rank drop of `d`. -/
def Retained (rank : U.Entry → ℕ) (d : ℕ) : Prop :=
  ∃ z : U.Entry, (z.data A).paired = 0 ∧
    (z.data A).rows = keep.val.map (e.jordan A a) ∧ rank e = d + rank z

namespace Change
variable {e A keep a} (C : e.Change A keep a)
  (rank : U.Entry → ℕ) (d : ℕ)

abbrev old := (U.source C.key C.bound C.co).swap.old

abbrev member (j : C.old.Occ) : U.Entry := ⟨C.key,C.bound,C.co,j⟩

/-- A weighted induction identity and the change of rank for constituents
of the induced representations. -/
def Induces : Prop :=
  ∃ (q : (B.P C.key).family.Full →+ (B.P e.key).family.Full)
    (I : B.S.Irr (B.P C.key).group → B.S.Irr (B.P e.key).group →₀ ℂ),
    (∀ j, q ((B.P C.key).family.gen j) = (B.P e.key).family.gen (C.f j)) ∧
    C.old.Branching e.row.swap.old q I ∧
    ∀ z, 0 < (I (C.old.label z) (e.row.swap.old.label e.index)).re →
      rank e = d + rank (C.member z)

/-- The reverse weighted identity for a derivative, with nonnegative
multiplicities, nonvanishing on the chosen representation and a rank formula. -/
def Differentiates : Prop :=
  ∃ (q : (B.P e.key).family.Full →+ (B.P C.key).family.Full)
    (D : B.S.Irr (B.P e.key).group → B.S.Irr (B.P C.key).group →₀ ℂ),
    (∀ j, q ((B.P e.key).family.gen (C.f j)) = (B.P C.key).family.gen j) ∧
    e.row.swap.old.Branching C.old q D ∧
    (∀ i σ, 0 ≤ (D (e.row.swap.old.label i) σ).re) ∧
    (∃ σ, 0 < (D (e.row.swap.old.label e.index) σ).re) ∧
    ∀ z, 0 < (D (e.row.swap.old.label e.index) (C.old.label z)).re →
      rank e = d + rank (C.member z)

variable {rank d}

private theorem retained (z : C.old.Occ) (hr : rank e = d + rank (C.member z))
    (hv : ∀ j, (C.member z).value j = e.value (C.f j)) : e.Retained A keep a rank d := by
  refine ⟨C.member z,?_,?_,hr⟩
  · change ((B.P C.key).bad.bind U.R.classes).card = 0
    rw [C.good,Multiset.zero_bind,Multiset.card_zero]
  · change Finset.univ.val.map ((C.member z).jordan A (C.member z).length) = _
    conv_rhs => rw [← C.covers, Finset.map_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun j _ => ?_
    have hj := congr (congr (congrArg JordanEntry.mk (C.base j)) (C.length j)) (hv j)
    exact hj

theorem Induces.retained {C : e.Change A keep a} (h : C.Induces rank d) :
    e.Retained A keep a rank d := by
  obtain ⟨q,I,hg,hb,hr⟩ := h
  obtain ⟨z,hz,hpos⟩ := hb.exists_source e.index
  refine C.retained z (hr z hpos) fun j => ?_
  have hv := DFunLike.congr_fun hz ((B.P C.key).family.gen j)
  change C.old.pairing z _ = e.row.swap.old.pairing e.index (q _) at hv
  exact hv.trans (congrArg (e.row.swap.old.pairing e.index) (hg j))

theorem Differentiates.retained {C : e.Change A keep a} (h : C.Differentiates rank d) :
    e.Retained A keep a rank d := by
  obtain ⟨q,D,hg,hb,hn,⟨σ,hσ⟩,hr⟩ := h
  obtain ⟨z,hz,rfl⟩ := hb.exists_target e.index σ (fun i => hn i σ) hσ
  refine C.retained z (hr z hσ) fun j => ?_
  have hv := DFunLike.congr_fun hz ((B.P e.key).family.gen (C.f j))
  change C.old.pairing z (q _) = e.row.swap.old.pairing e.index _ at hv
  exact (congrArg (C.old.pairing z) (hg j)).symm.trans hv

end Change

abbrev supportRank (rnk : ∀ G, B.S.Irr G → ℕ) := rnk _ (e.row.swap.old.label e.index)

def lower (j : (B.P e.key).I) := Function.update e.length j (e.length j - 2)

def Discrete : Prop := (B.P e.key).bad = 0 ∧ Distinct e.length (e.base A)

end Entry
open Packet Packet.JordanOrder
open scoped Classical
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {n : ℕ}
    {U : B.AubertFamily.{u,v,w,i,g,r,o,l} n} {A : U.Bases}

/-- Rank and weighted packet identities for the four changes of Jordan data.
All ranks and signs refer to the original labels in the same family. -/
structure Derivatives (A : U.Bases) where
  rank : ∀ G, B.S.Irr G → ℕ
  sign : ∀ e : U.Entry, e.sign = (-1 : ℂ) ^ e.supportRank rank
  parity : ∀ (e : U.Entry) j k, e.base A j = e.base A k → (Even (e.length j) ↔ Even (e.length k))
  identify : ∀ (e : U.Entry) j k, e.base A j = e.base A k → e.length j = e.length k →
    (B.P e.key).block j = (B.P e.key).block k
  positive : ∀ e : U.Entry, (B.P e.key).bad ≠ 0 → 0 < (e.data A).paired
  paired : ∀ e : U.Entry, (B.P e.key).bad ≠ 0 →
    ∃ C : e.Change A Finset.univ e.length, C.Induces (fun z => z.supportRank rank) (e.data A).paired
  repeated : ∀ e : U.Entry, (B.P e.key).bad = 0 → ∀ j k, j ≠ k →
    (B.P e.key).block j = (B.P e.key).block k →
    ∃ C : e.Change A ((Finset.univ.erase j).erase k) e.length,
      C.Induces (fun z => z.supportRank rank) (e.length j)
  shorten : ∀ e : U.Entry, e.Discrete A → ∀ j, CanLower e.length (e.base A) e.value j →
    ∃ C : e.Change A Finset.univ (e.lower j), C.Differentiates (fun z => z.supportRank rank) 1
  remove : ∀ e : U.Entry, e.Discrete A → ∀ j, e.length j = 2 → e.value j = 1 →
    ∃ C : e.Change A (Finset.univ.erase j) e.length, C.Differentiates (fun z => z.supportRank rank) 1
  terminal : ∀ e : U.Entry, e.Discrete A → Reduced e.length (e.base A) e.value → e.supportRank rank = 0

namespace Derivatives
variable (H : Derivatives A) (e : U.Entry)

private theorem split {α β : Type*} {u : Finset α} {j : α} (hj : j ∈ u) (f : α → β) :
    u.val.map f = f j ::ₘ (u.erase j).val.map f := by
  rw [Finset.erase_val, ← Multiset.map_cons, Multiset.cons_erase (show j ∈ u.val from hj)]

private theorem fields (z : U.Entry) (A : U.Bases) :
    z.data A = ⟨(z.data A).paired, Finset.univ.val.map (z.jordan A z.length), z.sign⟩ := rfl

private theorem zero (hb : (B.P e.key).bad = 0) (A : U.Bases) : (e.data A).paired = 0 := by
  change ((B.P e.key).bad.bind U.R.classes).card = 0
  rw [hb, Multiset.zero_bind, Multiset.card_zero]

private theorem ratio {z : U.Entry} {d : ℕ} (hr : e.supportRank H.rank = d + z.supportRank H.rank) :
    e.sign = (-1 : ℂ)^d * z.sign := by rw [H.sign, H.sign, hr, pow_add]

private theorem retained_data {z : U.Entry} {u : Finset (B.P e.key).I} {a : (B.P e.key).I → ℕ}
    (hz : (z.data A).paired = 0) (he : (z.data A).rows = u.val.map (e.jordan A a)) :
    z.data A = ⟨0, u.val.map (e.jordan A a), z.sign⟩ := by
  have h := congr (congr (congrArg (SignData.mk (α := U.R.Class)) hz) he) (rfl : z.sign = z.sign)
  exact h

include H
private theorem paired_step (hb : (B.P e.key).bad ≠ 0) :
    ∃ z : U.Entry, (e.data A).Step (z.data A) := by
  obtain ⟨C,hC⟩ := H.paired e hb
  obtain ⟨z,hz,he,hr⟩ := hC.retained
  refine ⟨z,?_⟩
  rw [fields e A, retained_data e hz he, H.ratio e hr]
  simpa only [zero_add] using SignData.Step.paired 0 _ z.sign _ (H.positive e hb)

private theorem repeated_step (hb : (B.P e.key).bad = 0) (j k : (B.P e.key).I) (hne : j ≠ k)
    (hbse : e.base A j = e.base A k) (hl : e.length j = e.length k) :
    ∃ z : U.Entry, (e.data A).Step (z.data A) := by
  have heq := H.identify e j k hbse hl
  have hv : e.value j = e.value k := (B.P e.key).generatorValue_eq _ heq
  obtain ⟨C,hC⟩ := H.repeated e hb j k hne heq
  obtain ⟨z,hz,he,hr⟩ := hC.retained
  have hk : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩
  have hj : e.jordan A e.length k = e.jordan A e.length j := by
    simp only [Entry.jordan, hbse, hl, hv]
  refine ⟨z,?_⟩
  rw [fields e A, zero e hb, retained_data e hz he, H.ratio e hr,
    split (Finset.mem_univ j), split hk, hj]
  have hs := SignData.Step.two 0 (((Finset.univ.erase j).erase k).val.map (e.jordan A e.length))
    z.sign (e.base A j) (e.value j) (e.length j) (e.length j)
    ((B.P e.key).generatorValue_sq _ j) (B.C.arthurPos _) (B.C.arthurPos _) Iff.rfl
  rw [show (e.length j + e.length j) / 2 = e.length j by omega] at hs
  exact hs

private theorem remove_step (hd : e.Discrete A) (j : (B.P e.key).I)
    (hl : e.length j = 2) (hv : e.value j = 1) : ∃ z : U.Entry, (e.data A).Step (z.data A) := by
  obtain ⟨C,hC⟩ := H.remove e hd j hl hv
  obtain ⟨z,hz,he,hr⟩ := hC.retained
  have hj : e.jordan A e.length j = ⟨e.base A j, 2, 1⟩ := by simp only [Entry.jordan,hl,hv]
  refine ⟨z,?_⟩
  rw [fields e A, zero e hd.1, retained_data e hz he, H.ratio e hr, split (Finset.mem_univ j), hj]
  exact SignData.Step.one _ _ _ _ 2 (by decide) (by decide)

private theorem shorten_step (hd : e.Discrete A) (j : (B.P e.key).I)
    (hj : CanLower e.length (e.base A) e.value j) : ∃ z : U.Entry, (e.data A).Step (z.data A) := by
  obtain ⟨C,hC⟩ := H.shorten e hd j hj
  obtain ⟨z,hz,he,hr⟩ := hC.retained
  have hu : (Finset.univ.erase j).val.map (e.jordan A (e.lower j)) =
      (Finset.univ.erase j).val.map (e.jordan A e.length) := by
    refine Multiset.map_congr rfl fun k hk => ?_
    have hne : k ≠ j := (Finset.mem_erase.mp hk).1
    simp only [Entry.jordan,Entry.lower,Function.update_of_ne hne]
  have h1 : e.jordan A e.length j = ⟨e.base A j, e.length j - 2 + 2, e.value j⟩ := by
    rw [Nat.sub_add_cancel hj.1.le]; rfl
  have h2 : e.jordan A (e.lower j) j = ⟨e.base A j, e.length j - 2, e.value j⟩ := by
    simp only [Entry.jordan, Entry.lower, Function.update_self]
  refine ⟨z,?_⟩
  rw [fields e A, zero e hd.1, retained_data e hz he, H.ratio e hr,
    split (Finset.mem_univ j) (e.jordan A e.length),
    split (Finset.mem_univ j) (e.jordan A (e.lower j)),hu,h1,h2]
  exact SignData.Step.shorten _ _ _ _ _ _ (Nat.sub_pos_of_lt hj.1)

theorem reductions : U.Reductions A := by
  intro x hn
  have hs : ∀ j, x.value j ^ 2 = 1 := (B.P x.key).generatorValue_sq _
  by_cases hb : (B.P x.key).bad = 0
  · by_cases hd : Distinct x.length (x.base A)
    · have hx : x.Discrete A := ⟨hb,hd⟩
      rcases derivative_or_reduced (a := x.length) (ρ := x.base A) hs with
        ⟨j,hj⟩ | ⟨j,hl,hv⟩ | hr
      · exact H.shorten_step x hx j hj
      · exact H.remove_step x hx j hl hv
      · have hsign : x.sign = 1 := by rw [H.sign, H.terminal x hx hr, pow_zero]
        exact (hn ⟨hb,hsign,fun b _ => hr.chains hd (fun _ => B.C.arthurPos _) (H.parity x) hs b⟩).elim
    · unfold Distinct at hd
      push Not at hd
      obtain ⟨j,k,hbase,hl,hne⟩ := hd
      exact H.repeated_step x hb j k hne hbase hl
  · exact H.paired_step x hb

end Derivatives
end Langlands.Endoscopy.Classification.PacketTable.AubertFamily
