import Langlands.Endoscopy.CoTempered.JacquetSpectrum

/-! # The full-multiplicity criterion in block coordinates -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet ECR Multiset
open scoped Classical
universe w v a i o r

namespace JacquetSpectrum.Top
variable {W : Type w} {ρ : W} {d : ℕ}

private theorem shorten_map (hd : 2 ≤ d) (φ : Multiset (W × ℕ)) :
    (φ.filter fun x => ¬ (x = (ρ,d) ∧ d = 2)).map (shortenLabel (ρ,d)) =
      lowerBlocks ρ d φ := by
  unfold lowerBlocks
  induction φ using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    by_cases h : x = (ρ,d)
    · subst x
      rcases hd.eq_or_lt with rfl | hlt
      · rw [filter_cons_of_neg s, ih, filter_cons_of_neg s] <;> simp
      · rw [filter_cons_of_pos s, map_cons, ih, filter_cons_of_neg s, count_cons_self]
          <;> simp [hlt, Nat.ne_of_gt hlt, replicate_succ, shortenLabel]
    · rw [filter_cons_of_pos s, map_cons, ih, filter_cons_of_pos s,
        count_cons_of_ne (Ne.symm h), cons_add] <;> simp [shortenLabel,h]

variable {X : JacquetSpectrum.{w,v,a} W} [DecidableEq W] {σ : X.Rep}
    (D : X.Top.{w,v,a,i,o,r} σ ρ d)

theorem source_mem {c : W} {e : ℕ} : (c,e) ∈ X.param σ ↔ ∃ z, D.A.label z = (c,e) := by
  rw [D.sourceParam]
  simp

theorem value {c : W} {e : ℕ} {z : D.ι} (hz : D.A.label z = (c,e)) :
    X.gen σ c e = D.L.pairing D.occ (D.P.gen z) := by
  simpa only [hz] using D.sourceGen z

include D in
theorem generator_sq (hm : (ρ,d) ∈ X.param σ) : X.gen σ ρ d ^ 2 = 1 := by
  obtain ⟨z,hz⟩ := D.source_mem.mp hm
  have he : Packet.e z + Packet.e z = 0 := funext fun k => CharTwo.add_self_eq_zero (Packet.e z k)
  rw [D.value hz, GoodFamily.gen, sq, ← AddChar.map_add_eq_mul, ← _root_.map_add, he,
    _root_.map_zero, AddChar.map_zero_eq_one]

include D in
theorem vanishing_iff (hm : (ρ,d) ∈ X.param σ) : X.system.deriv ρ d σ = none ↔
    (3 ≤ d ∧ (ρ,d-2) ∈ X.param σ ∧ X.gen σ ρ d ≠ X.gen σ ρ (d-2)) ∨
      (d = 2 ∧ X.gen σ ρ 2 = -1) := by
  rw [D.none_iff, D.power_zero_iff]
  constructor
  · rintro (⟨hd,z,hz,he⟩ | ⟨hd,z,y,hz,hy,he⟩)
    · right
      change d = 2 at hd
      exact ⟨hd, by rw [← hd, D.value hz, he]⟩
    · exact .inl ⟨hd, D.source_mem.mpr ⟨y,hy⟩, by rw [D.value hz, D.value hy]; exact he⟩
  · obtain ⟨z,hz⟩ := D.source_mem.mp hm
    rintro (⟨hd,hm,he⟩ | ⟨rfl,he⟩)
    · obtain ⟨y,hy⟩ := D.source_mem.mp hm
      exact .inr ⟨hd,z,y,hz,hy,by rwa [← D.value hz, ← D.value hy]⟩
    · exact .inl ⟨rfl,z,hz,by rwa [← D.value hz]⟩

theorem lower_param (j : D.M.Occ) : X.param (D.target j) = lowerBlocks ρ d (X.param σ) := by
  rw [D.targetParam, D.sourceParam, ← shorten_map (show 2 ≤ d from D.A.length),
    Multiset.filter_map, map_map]
  rw [← Finset.filter_val]
  trans (Finset.univ.map D.A.f).val.map (shortenLabel (ρ,d) ∘ D.A.label)
  · rw [Finset.map_val, map_map]
    rfl
  · apply congrArg (Multiset.map _)
    apply congrArg Finset.val
    ext z
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, Function.comp_apply]
    change z ∈ Set.range D.A.f ↔ ¬ (D.A.label z = (ρ,d) ∧ d = 2)
    rw [← D.A.missing, not_not]

include D in
theorem target_of_deriv {τ : X.Rep} (h : X.system.deriv ρ d σ = some τ) :
    ∃ j, D.target j = τ := by
  obtain ⟨j,hj⟩ := D.of_nonzero (fun h0 => by rw [D.none_iff.mpr h0] at h; contradiction)
  exact ⟨j, Option.some.inj (hj.symm.trans h)⟩

theorem retained {j : D.M.Occ} (h : X.system.deriv ρ d σ = some (D.target j))
    {c : W} {e : ℕ} (hm : (c,e) ∈ X.param σ) (hkeep : ¬ ((c,e) = (ρ,d) ∧ d = 2)) :
    let l := shortenLabel (ρ,d) (c,e)
    X.gen (D.target j) l.1 l.2 = X.gen σ c e := by
  obtain ⟨z,hz⟩ := D.source_mem.mp hm
  have hr : z ∈ Set.range D.A.f := by
    by_contra hn
    apply hkeep
    rw [← hz]
    exact (D.A.missing z).mp hn
  obtain ⟨y,rfl⟩ := hr
  have ht := D.targetGen j y
  rw [hz] at ht
  rw [D.value hz, (D.single_iff j).mp h, D.A.respects.quotient_gen]
  exact ht

end JacquetSpectrum.Top

theorem jacquetCriterion : JacquetCriterionStatement.{w,v,a,i,o,r} := by
  intro W _ X hs htop
  constructor
  · intro σ c e hm
    rcases lt_or_ge e 2 with he | he
    · exact hs σ c e he hm
    · obtain ⟨D⟩ := htop σ c e he hm
      exact D.generator_sq hm
  · intro σ ρ d hd hm
    obtain ⟨D⟩ := htop σ ρ d hd hm
    exact D.vanishing_iff hm
  · intro σ τ ρ d hd hm h
    obtain ⟨D⟩ := htop σ ρ d hd hm
    obtain ⟨j,rfl⟩ := D.target_of_deriv h
    exact D.lower_param j
  · intro σ τ ρ d hd hm h
    obtain ⟨D⟩ := htop σ ρ d (by omega) hm
    obtain ⟨j,rfl⟩ := D.target_of_deriv h
    simpa only [shortenLabel, ite_true] using! D.retained h hm (by omega)
  · intro σ τ ρ d hd hm h c e hc hn
    obtain ⟨D⟩ := htop σ ρ d hd hm
    obtain ⟨j,rfl⟩ := D.target_of_deriv h
    simpa only [shortenLabel, ite_eq_right hn] using! D.retained h hc (fun h => hn h.1)

end Langlands.Endoscopy.CoTempered
