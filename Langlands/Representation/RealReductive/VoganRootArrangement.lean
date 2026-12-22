import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith

/-! # Crossing a single root wall in a finite arrangement -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open Filter Topology
universe u
variable {W : Type u} [AddCommGroup W] [Module ℝ W]

/-- A finite set of vectors closed under negation and reduced on each real line. -/
structure RootArrangement (W : Type u) [AddCommGroup W] [Module ℝ W] where
  roots : Set W
  finite : roots.Finite
  neg : ∀ {α}, α ∈ roots → -α ∈ roots
  reduced : ∀ {α β} {r : ℝ}, α ∈ roots → β ∈ roots → β = r • α → β = α ∨ β = -α

namespace RootArrangement
variable {Φ : RootArrangement W} {S T : Set W} {α : W}
local notation "D" => Module.Dual ℝ W

/-- Roots positive for a regular linear functional. -/
def Chamber (Φ : RootArrangement W) (S : Set W) : Prop :=
  ∃ p : D, (∀ a ∈ Φ.roots, p a ≠ 0) ∧ ∀ a, a ∈ S ↔ a ∈ Φ.roots ∧ 0 < p a

/-- A supporting wall with one vanishing positive root. -/
def Wall (S : Set W) (α : W) : Prop :=
  ∃ f : D, f α = 0 ∧ ∀ b ∈ S, b ≠ α → 0 < f b

/-- Change the sign of one root. -/
def cross (S : Set W) (α : W) : Set W := insert (-α) (S \ {α})

theorem Chamber.subset (h : Φ.Chamber S) : S ⊆ Φ.roots := by
  obtain ⟨_,_,he⟩ := h
  exact fun a ha => ((he a).mp ha).1

theorem Chamber.finite (h : Φ.Chamber S) : S.Finite := Φ.finite.subset h.subset

theorem Chamber.neg_mem (h : Φ.Chamber S) (ha : α ∈ Φ.roots) : -α ∈ S ↔ α ∉ S := by
  obtain ⟨p,hp,he⟩ := h
  rw [he,he,map_neg,and_iff_right (Φ.neg ha),and_iff_right ha,neg_pos,not_lt]
  exact (lt_iff_le_and_ne).trans (and_iff_left (hp _ ha))

theorem Chamber.eq_of_subset (h : Φ.Chamber S) (g : Φ.Chamber T) (hle : S ⊆ T) : S = T := by
  refine le_antisymm hle fun a ha => ?_
  by_contra hn
  exact (g.neg_mem (g.subset ha)).mp (hle ((h.neg_mem (g.subset ha)).mpr hn)) ha

private theorem small_positive (p q : D) (a : W) (ha : 0 < p a) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (p + t • q) a := by
  have hc : Continuous (fun t : ℝ => p a + t * q a) := by fun_prop
  apply Eventually.filter_mono nhdsWithin_le_nhds
  exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using ha : 0 < p a + 0 * q a))

/-- Realize the lexicographic choice by a single small perturbation. -/
theorem chamber_lex (Φ : RootArrangement W) (p q : D)
    (h : ∀ a ∈ Φ.roots, p a = 0 → q a ≠ 0) :
    Φ.Chamber {a | a ∈ Φ.roots ∧ (0 < p a ∨ (p a = 0 ∧ 0 < q a))} := by
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ Φ.roots,
      (p+t • q) a ≠ 0 ∧ (0 < (p+t • q) a ↔ 0 < p a ∨ (p a = 0 ∧ 0 < q a)) := by
    apply Φ.finite.eventually_all.mpr
    intro a ha
    rcases lt_trichotomy 0 (p a) with hp|hp|hp
    · filter_upwards [small_positive p q a hp] with t ht
      exact ⟨ht.ne',iff_of_true ht (.inl hp)⟩
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      simp [hp.symm,ht'.ne',h _ ha hp.symm,mul_pos_iff_of_pos_left ht']
    · filter_upwards [small_positive p q (-a) (by rw [map_neg]; exact neg_pos.mpr hp)] with t ht
      rw [map_neg,neg_pos] at ht
      exact ⟨ht.ne,iff_of_false ht.not_gt (by simp [hp.not_gt,hp.ne])⟩
  obtain ⟨t,ht⟩ := he.exists
  refine ⟨p+t • q,fun a ha => (ht a ha).1,fun a => and_congr_right fun ha => (ht a ha).2.symm⟩

theorem Chamber.cross (h : Φ.Chamber S) (ha : α ∈ S) (hw : Wall S α) :
    Φ.Chamber (RootArrangement.cross S α) := by
  obtain ⟨f,hf,hpos⟩ := hw
  obtain ⟨p,hp,he⟩ := h
  have hg := Φ.chamber_lex f (-p) (fun a hb _ => neg_ne_zero.mpr (hp a hb))
  have hl (a : W) (hb : a ∈ Φ.roots) : a ∈ S ∨ -a ∈ S := by
    rcases lt_or_gt_of_ne (hp a hb) with hn|hn
    · exact Or.inr ((he _).mpr ⟨Φ.neg hb,by rw [map_neg,neg_pos]; exact hn⟩)
    · exact Or.inl ((he _).mpr ⟨hb,hn⟩)
  have hpa := ((he α).mp ha).2
  convert hg using 1
  ext a
  change (a = -α ∨ a ∈ S ∧ a ≠ α) ↔ _
  simp only [Set.mem_ofPred_eq,LinearMap.neg_apply,neg_pos]
  constructor
  · rintro (rfl|⟨hb,hne⟩)
    · exact ⟨Φ.neg ((he α).mp ha).1,.inr ⟨by rw [map_neg,hf,neg_zero],by rw [map_neg,neg_neg_iff_pos]; exact hpa⟩⟩
    · exact ⟨((he _).mp hb).1,.inl (hpos _ hb hne)⟩
  · rintro ⟨hb,hb'⟩
    rcases hl a hb with hs|hs
    · right
      refine ⟨hs,fun eq => ?_⟩
      subst a
      simp [hf,hpa.not_gt] at hb'
    · left
      by_contra hne
      have han : -a ≠ α := mt neg_eq_iff_eq_neg.mp hne
      have hh := hpos _ hs han
      rw [map_neg,neg_pos] at hh
      exact hb'.elim hh.not_gt (fun hh' => hh.ne hh'.1)

private theorem perturb (hf : S.Finite) (p : D) (hp : ∀ a ∈ S, 0 < p a)
    (V : Set W) (hv : V.Finite) :
    ∃ f : D, (∀ a ∈ S, 0 < f a) ∧ ∀ v ∈ V, v ≠ 0 → f v ≠ 0 := by
  let U := V \ {0}
  have hu : U.Finite := hv.sdiff
  let : Finite U := hu
  obtain ⟨d,hd⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun x : U => x.val) (fun x => x.property.2)
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ S, 0 < (p+t • d) a :=
    hf.eventually_all.mpr fun a ha => small_positive p d a (hp a ha)
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ v ∈ U, (p+t • d) v ≠ 0 := by
    apply hu.eventually_all.mpr
    intro v h
    by_cases he : p v = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hpos : 0 < t := ht
      exact (show p v + t * d v ≠ 0 by rw [he,zero_add]; exact mul_ne_zero hpos.ne' (hd ⟨v,h⟩))
    have hc : Continuous (fun t : ℝ => p v + t * d v) := by fun_prop
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact hc.continuousAt.eventually_ne (show p v + 0 * d v ≠ 0 by simpa using he)
  obtain ⟨t,hs',ht'⟩ := (hs.and ht).exists
  exact ⟨p+t • d,hs',fun v h hne => ht' v ⟨h,hne⟩⟩

private theorem separate_ratios (h : Φ.Chamber S) (q : D) (hq : ∀ a ∈ Φ.roots, q a ≠ 0) :
    ∃ f : D, (∀ a ∈ S, 0 < f a) ∧ Set.InjOn (fun a => q a / f a) S := by
  let v : W × W → W := fun x => q x.2 • x.1 - q x.1 • x.2
  have hf := (h.finite.prod h.finite).image v
  have hs := h.finite
  obtain ⟨p,_,hp⟩ := h
  have hu (a) (ha : a ∈ S) := ((hp a).mp ha).2
  obtain ⟨f,hf',hn⟩ := perturb hs p hu _ hf
  refine ⟨f,hf',?_⟩
  intro a ha b hb heq
  have ha' := ((hp a).mp ha).1
  have hb' := ((hp b).mp hb).1
  have he : v (a,b) = 0 := by
    by_contra hne
    apply hn _ (Set.mem_image_of_mem v (show (a,b) ∈ S ×ˢ S from ⟨ha,hb⟩)) hne
    change f (q b • a - q a • b) = 0
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,sub_eq_zero]
    exact ((div_eq_div_iff (hf' a ha).ne' (hf' b hb).ne').mp heq).symm
  have e : q b • a = q a • b := sub_eq_zero.mp he
  have hb'' : b = ((q a)⁻¹ * q b) • a := by rw [← smul_smul, e, inv_smul_smul₀ (hq a ha')]
  rcases Φ.reduced ha' hb' hb'' with hba|hba
  · exact hba.symm
  · have hh := hu b hb
    rw [hba,map_neg,neg_pos] at hh
    exact (hh.not_gt (hu a ha)).elim

theorem Chamber.exists_wall (h : Φ.Chamber S) (g : Φ.Chamber T) (hne : S ≠ T) :
    ∃ a ∈ S, a ∉ T ∧ Wall S a := by
  obtain ⟨b,hb,hb'⟩ := Set.not_subset.mp (mt (h.eq_of_subset g) hne)
  obtain ⟨q,hq,ht⟩ := g
  obtain ⟨p,hp,hi⟩ := separate_ratios h q hq
  obtain ⟨a,ha,hmin⟩ := Set.exists_min_image S (fun a => q a / p a) h.finite ⟨b,hb⟩
  have hneg : q b < 0 := lt_of_le_of_ne (le_of_not_gt (fun e => hb' ((ht b).mpr ⟨h.subset hb,e⟩)))
    (hq b (h.subset hb))
  have hn := (hmin b hb).trans_lt (div_neg_of_neg_of_pos hneg (hp b hb))
  refine ⟨a,ha,fun he => hn.not_gt (div_pos ((ht a).mp he).2 (hp a ha)),q - (q a / p a) • p,?_,?_⟩
  · change q a - q a / p a * p a = 0
    rw [div_mul_cancel₀ _ (hp a ha).ne',sub_self]
  · intro x hx hne
    change 0 < q x - q a / p a * p x
    apply sub_pos.mpr
    apply (lt_div_iff₀ (hp x hx)).mp
    exact lt_of_le_of_ne (hmin x hx) fun e => hne (hi ha hx e).symm

/-- Induction along a gallery which changes only signs disputed by its endpoints.
Each crossing removes one of the original positive roots. -/
theorem Chamber.gallery (h : Φ.Chamber S) (g : Φ.Chamber T)
    (P : Set W → Prop) (init : P S)
    (step : ∀ U, Φ.Chamber U → S ∩ T ⊆ U → U ⊆ S ∪ T →
      ∀ a ∈ S, a ∉ T → a ∈ U → Wall U a → P U → P (RootArrangement.cross U a)) :
    P T := by
  suffices ∀ n : ℕ, ∀ U, (U \ T).ncard = n → Φ.Chamber U → S ∩ T ⊆ U →
      U ⊆ S ∪ T → P U → P T from
    this _ S rfl h Set.inter_subset_left Set.subset_union_left init
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hn hu hlo hhi hp
    by_cases he : U = T
    · exact he ▸ hp
    obtain ⟨a,ha,hat,hw⟩ := hu.exists_wall g he
    have has : a ∈ S := (hhi ha).resolve_right hat
    have hneg := (g.neg_mem (hu.subset ha)).mpr hat
    have hlt : RootArrangement.cross U a \ T ⊂ U \ T := by
      constructor
      · rintro b ⟨(rfl | hb),hbt⟩
        · exact (hbt hneg).elim
        exact ⟨hb.1,hbt⟩
      · intro hs
        obtain ⟨(he | hb),_⟩ := hs ⟨ha,hat⟩
        · exact hat (he.symm ▸ hneg)
        exact hb.2 rfl
    refine ih _ ((Set.ncard_lt_ncard hlt hu.finite.sdiff).trans_eq hn) _
      rfl (hu.cross ha hw) ?_ ?_ (step U hu hlo hhi a has hat ha hw hp)
    · intro b hb
      exact Or.inr ⟨hlo hb,fun he => hat ((show b = a from he) ▸ hb.2)⟩
    · rintro b (rfl | hb)
      · exact Or.inr hneg
      exact hhi hb.1

end RootArrangement
end Langlands.RealReductive
