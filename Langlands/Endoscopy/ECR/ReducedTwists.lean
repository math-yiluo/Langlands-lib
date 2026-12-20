import Langlands.Endoscopy.ECR.PreviousDerivative
import Langlands.Endoscopy.ECR.TopPacketDerivative

/-! # Reduction along one cuspidal line for a tempered representation -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Packet
open scoped Classical
variable {U W : Type*}

/-- The endpoint associated to a Jordan block of length `d`. -/
def blockExponent (d : ℕ) : ℝ := ((d : ℝ) - 1) / 2

theorem blockExponent_pos {d : ℕ} (hd : 2 ≤ d) : 0 < blockExponent d := by
  exact div_pos (sub_pos.mpr (by exact_mod_cast (show 1 < d from hd))) (by norm_num)

/-- The alternating predecessor requirement at a present block, with the
formal initial value at length zero expressed separately. -/
def BlockSignCondition (m : ℕ → ℕ) (e : ℕ → ℂ) (d : ℕ) : Prop :=
  (d = 2 ∧ e d = -1) ∨ (2 < d ∧ 0 < m (d-2) ∧ e d = -e (d-2))

section Signs
variable {ι κ I J : Type*} [Fintype ι] [Fintype κ]
    {P : GoodFamily ι} {Q : GoodFamily κ} {ρ : W} {d : ℕ}
    {A : JordanShortening P Q (ρ,d)} {L : PairedPacket I P.Full} {M : PairedPacket J Q.Full}
    {F : Module.End ℕ (U →₀ ℕ)} {s : I ↪ U} {t : J ↪ U}

/-- The individual first-derivative test at a block of multiplicity one.
Only the good occurrences at the two indicated lengths need to be identified. -/
theorem TopPacketDerivative.first_zero_iff (H : TopPacketDerivative A L M F 1 s t)
    (hr : DerivativeRank F 1 s t) (i : L.Occ) (m : ℕ → ℕ) (e : ℕ → ℂ)
    (hu : ∃ a, A.label a = (ρ,d))
    (hl : 2 < d → ((∃ a, A.label a = (ρ,d-2)) ↔ 0 < m (d-2)))
    (he : ∀ a j, A.label a = (ρ,j) → L.pairing i (P.gen a) = e j) :
    F (Finsupp.single (s (L.label i)) 1) = 0 ↔ BlockSignCondition m e d := by
  have h := H.power_zero_iff hr i
  rw [pow_one] at h
  rw [h]
  have sqv (a : ι) (j : ℕ) (ha : A.label a = (ρ,j)) : e j ^ 2 = 1 := by
    rw [← he a j ha]
    have hz : Packet.e a + Packet.e a = 0 := funext fun k => CharTwo.add_self_eq_zero _
    rw [GoodFamily.gen,sq,← AddChar.map_add_eq_mul,← map_add,hz,map_zero,AddChar.map_zero_eq_one]
  obtain ⟨u,hu⟩ := hu
  constructor
  · rintro (⟨hd,a,ha,hs⟩ | ⟨hd,a,b,ha,hb,hs⟩)
    · exact Or.inl ⟨hd,(he a d ha).symm.trans hs⟩
    · refine Or.inr ⟨hd,(hl hd).mp ⟨b,hb⟩,?_⟩
      rw [he a d ha, he b (d-2) hb] at hs
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp ((sqv a d ha).trans (sqv b _ hb).symm)).resolve_left hs
  · rintro (⟨hd,hs⟩ | ⟨hd,hb,hs⟩)
    · exact Or.inl ⟨hd,u,hu,(he u d hu).trans hs⟩
    · obtain ⟨b,hb⟩ := (hl hd).mpr hb
      refine Or.inr ⟨hd,u,b,hu,hb,?_⟩
      rw [he u d hu,he b (d-2) hb,hs]
      have hn := sqv b (d-2) hb
      rcases sq_eq_one_iff.mp hn with h | h <;> rw [h] <;> norm_num

end Signs

/-- Data for all real twists of one unitary supercuspidal. `negative` is
the tempered Casselman bound, `support` is the absent-block test. The
last two fields concern disjoint multiplicity ranges. -/
structure TwistDerivatives (F : ℝ → Module.End ℕ (U →₀ ℕ)) (p : U)
    (m : ℕ → ℕ) (e : ℕ → ℂ) : Prop where
  negative : ∀ x, x < 0 → F x (Finsupp.single p 1) = 0
  support : ∀ x, 0 < x → F x (Finsupp.single p 1) ≠ 0 →
    ∃ d, 2 ≤ d ∧ x = blockExponent d ∧ 0 < m d
  simple : ∀ d, 2 ≤ d → m d = 1 →
    (F (blockExponent d) (Finsupp.single p 1) = 0 ↔ BlockSignCondition m e d)
  repeated : ∀ d, 2 ≤ d → 2 ≤ m d → (F (blockExponent d) ^ m d) (Finsupp.single p 1) = 0 →
    Nonempty (PreviousDerivative (F (blockExponent d)) p (m d))

/-- Multiplicity and generator conditions for one fixed unitary cuspidal class. -/
def ReducedBlocks (m : ℕ → ℕ) (e : ℕ → ℂ) : Prop :=
  (∀ d, 2 ≤ d → m d ≤ 1) ∧
  (∀ d, 2 < d → 0 < m d → 0 < m (d-2) ∧ e d = -e (d-2)) ∧
  (0 < m 2 → e 2 = -1)

namespace TwistDerivatives
variable {F : ℝ → Module.End ℕ (U →₀ ℕ)} {p : U} {m : ℕ → ℕ} {e : ℕ → ℂ}
    (H : TwistDerivatives F p m e)
include H

theorem repeated_nonzero {d : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m d) :
    F (blockExponent d) (Finsupp.single p 1) ≠ 0 := by
  intro hz
  have h (j : ℕ) (hj : 0 < j) : (F (blockExponent d) ^ j) (Finsupp.single p 1) = 0 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [pow_succ,Module.End.mul_apply,hz,map_zero]
  have ht := h (m d) (by omega)
  obtain ⟨D⟩ := H.repeated d hd hm ht
  exact D.nonzero ht (h _ (by omega))

theorem reduced_iff : (∀ x, x ≠ 0 → F x (Finsupp.single p 1) = 0) ↔ ReducedBlocks m e := by
  constructor
  · intro h
    have cut (d : ℕ) (hd : 2 ≤ d) := h _ (blockExponent_pos hd).ne'
    have bound (d : ℕ) (hd : 2 ≤ d) : m d ≤ 1 := by
      by_contra! he
      exact H.repeated_nonzero hd he (cut d hd)
    have sign (d : ℕ) (hd : 2 ≤ d) (hm : 0 < m d) : BlockSignCondition m e d :=
      (H.simple d hd (le_antisymm (bound d hd) hm)).mp (cut d hd)
    refine ⟨bound,?_,?_⟩
    · intro d hd hm
      exact ((sign d hd.le hm).resolve_left (fun h => hd.ne h.1.symm)).2
    · intro hm
      exact ((sign 2 le_rfl hm).resolve_right (fun h => (lt_irrefl 2) h.1)).2
  · rintro ⟨hb,ha,ht⟩ x hx
    rcases lt_or_gt_of_ne hx with hn | hp
    · exact H.negative x hn
    by_contra h
    obtain ⟨d,hd,rfl,hm⟩ := H.support x hp h
    apply h
    apply (H.simple d hd (le_antisymm (hb d hd) hm)).mpr
    rcases hd.eq_or_lt with he | he
    · subst d; exact Or.inl ⟨rfl,ht hm⟩
    · exact Or.inr ⟨he,ha d he hm⟩

end TwistDerivatives

/-- A discrete parameter cannot contain a length-one constituent together
with its conjugate dual, counted with multiplicity. -/
theorem no_unitary_pair [DecidableEq W] {φ : Multiset (W × ℕ)} {dual : W → W}
    (hn : φ.Nodup) (hs : ∀ ρ, (ρ,1) ∈ φ → dual ρ = ρ) (ρ : W) :
    ¬ ({(ρ,1),(dual ρ,1)} : Multiset (W × ℕ)) ≤ φ := by
  intro h
  have hρ := hs ρ (Multiset.mem_of_le h (by simp))
  rw [hρ] at h
  have h₂ := (Multiset.count_le_of_le (ρ,1) h).trans
    (Multiset.nodup_iff_count_le_one.mp hn _)
  simp at h₂

/-- The supercuspidality test, given detection by cuspidal Jacquet
constituents and the parameter of a unitary parabolic induction. -/
theorem supercuspidal_iff_reducedBlocks [DecidableEq W]
    {φ : Multiset (W × ℕ)} {dual : W → W} {p : U} {e : W → ℕ → ℂ}
    {F : W → ℝ → Module.End ℕ (U →₀ ℕ)} {supercuspidal discrete : Prop}
    (H : ∀ ρ, TwistDerivatives (F ρ) p (fun d => φ.count (ρ,d)) (e ρ))
    (hd : supercuspidal → discrete)
    (hz : supercuspidal → ∀ ρ x, F ρ x (Finsupp.single p 1) = 0)
    (detect : ¬ supercuspidal → ∃ ρ x, F ρ x (Finsupp.single p 1) ≠ 0)
    (pair : ∀ ρ, F ρ 0 (Finsupp.single p 1) ≠ 0 →
      ({(ρ,1),(dual ρ,1)} : Multiset (W × ℕ)) ≤ φ)
    (hn : discrete → φ.Nodup) (hs : discrete → ∀ ρ, (ρ,1) ∈ φ → dual ρ = ρ) :
    supercuspidal ↔ discrete ∧ ∀ ρ, ReducedBlocks (fun d => φ.count (ρ,d)) (e ρ) := by
  constructor
  · intro h
    exact ⟨hd h, fun ρ => (H ρ).reduced_iff.mp (fun x _ => hz h ρ x)⟩
  · rintro ⟨h,r⟩
    by_contra hc
    obtain ⟨ρ,x,hx⟩ := detect hc
    by_cases h₀ : x = 0
    · subst x
      exact no_unitary_pair (hn h) (hs h) ρ (pair ρ hx)
    · exact hx ((H ρ).reduced_iff.mpr (r ρ) x h₀)

end Langlands.Endoscopy.ECR
