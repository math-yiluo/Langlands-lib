import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorCuts
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentComplexStrings
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentQuotient

/-! # Upper endpoints of two strings under exterior translation -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean

/-- The upper endpoint is separated from all smaller values. If it is absent,
the next value occurs once, the degree is at least the length, and equality
forces exactly the upper string to move. -/
def ExteriorUpperBound (l : Multiset ℂ) (r p : ℕ) (u v : ℂ) : Prop :=
  (∀ z ∈ l, z = u ∨ z.re ≤ u.re - 1) ∧
  ((∀ z ∈ l, z.re ≤ u.re - 1) →
    (∃ m : Multiset ℂ, l = {u-1} + m ∧ ∀ z ∈ m, z.re ≤ u.re - 2) ∧
    r ≤ p ∧ (p = r → l = realSegmentComplexString r (u-1) + realSegmentComplexString r v))

namespace ExteriorUpperBound
variable {a b d e l : Multiset ℂ} {r p q i j k : ℕ} {u v : ℂ}

theorem string_succ (r : ℕ) (u : ℂ) : realSegmentComplexString (r+1) u =
    {u} + realSegmentComplexString r (u-1) := by
  unfold realSegmentComplexString
  rw [Fin.sum_univ_succ,Fin.val_zero,Nat.cast_zero,sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.val_succ,Nat.cast_add,Nat.cast_one,add_comm _ (1 : ℂ),← sub_sub]

theorem string_shift (r : ℕ) (u s : ℂ) :
    (realSegmentComplexString r u).map (fun z => z+s) = realSegmentComplexString r (u+s) := by
  induction r generalizing u with
  | zero => simp [realSegmentComplexString]
  | succ r ih =>
    rw [string_succ,string_succ (u := u+s),Multiset.map_add,Multiset.map_singleton,ih,
      sub_add_eq_add_sub]

theorem shift (h : ExteriorUpperBound l r p u v) (s : ℂ) :
    ExteriorUpperBound (l.map (fun z => z+s)) r p (u+s) (v+s) := by
  constructor
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz
    rcases h.1 _ hy with rfl|hle
    · exact Or.inl rfl
    · right; simp only [Complex.add_re]; linarith
  intro hcap
  obtain ⟨⟨m,hm,hm'⟩,hp,he⟩ := h.2 (by
    intro z hz
    have ht := hcap (z+s) (Multiset.mem_map.mpr ⟨z,hz,rfl⟩)
    simp only [Complex.add_re] at ht
    linarith)
  refine ⟨⟨m.map (fun z => z+s),?_,?_⟩,hp,fun ep => ?_⟩
  · rw [hm,Multiset.map_add,Multiset.map_singleton,sub_add_eq_add_sub]
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz
    simp only [Complex.add_re]
    linarith [hm' _ hy]
  · rw [he ep,Multiset.map_add,string_shift,string_shift,sub_add_eq_add_sub]

/-- The two decompositions cut at opposite ends. For a segment of length two
an additional hypothesis excludes two equal next-to-highest values. -/
theorem extend (hr : 0 < r) (he : a + b = l) (hf : d + e = l) (hdeg : i+j = k)
    (ha : ExteriorUpperBound a r p u v)
    (hb : ExteriorUpperBound b 1 q (u-r) (v-r))
    (hd : ExteriorUpperBound d 1 i u v)
    (he' : ExteriorUpperBound e r j (u-1) (v-1))
    (hwall : r = 1 → ¬ ({u-1} + {u-1} : Multiset ℂ) ≤ l) :
    ExteriorUpperBound l (r+1) k u v := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hb' (z : ℂ) (hz : z ∈ b) : z = u-1 ∧ r = 1 ∨ z.re ≤ u.re-2 := by
    rcases hb.1 z hz with rfl|h
    · by_cases ht : r = 1
      · left; simp [ht]
      · have ht' : (2 : ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
        right; simp only [Complex.sub_re,Complex.natCast_re]; linarith
    · simp only [Complex.sub_re,Complex.natCast_re] at h
      right; linarith
  constructor
  · intro z hz
    rw [← he,Multiset.mem_add] at hz
    rcases hz with h|h
    · exact ha.1 z h
    right
    rcases hb' _ h with ⟨rfl,_⟩|hh
    · simp
    · linarith
  intro hcap
  obtain ⟨⟨m,hm,hm'⟩,_⟩ := ha.2 (fun z hz => hcap z (he ▸ Multiset.mem_add.mpr (Or.inl hz)))
  have hl : l = {u-1} + (m+b) := by rw [← he,hm,add_assoc]
  have hrest (z : ℂ) (hz : z ∈ m+b) : z.re ≤ u.re-2 := by
    rcases Multiset.mem_add.mp hz with h|h
    · exact hm' _ h
    rcases hb' _ h with ⟨rfl,hr1⟩|hle
    · exfalso
      apply hwall hr1
      rw [hl]
      exact add_le_add_right (Multiset.singleton_le.mpr (Multiset.mem_add.mpr (Or.inr h))) _
    exact hle
  obtain ⟨⟨m',hm'',_⟩,hi,ei⟩ := hd.2 (fun z hz => hcap z (hf ▸ Multiset.mem_add.mpr (Or.inl hz)))
  have hm'e : m'+e = m+b := by
    apply add_left_cancel (a := ({u-1} : Multiset ℂ))
    rw [← add_assoc,← hm'',hf,← hl]
  obtain ⟨_,hj,ej⟩ := he'.2 (by
    intro z hz
    have ht := hrest z (hm'e ▸ Multiset.mem_add.mpr (Or.inr hz))
    simp only [Complex.sub_re,Complex.one_re]
    linarith)
  refine ⟨⟨m+b,hl,hrest⟩,by omega,fun hk => ?_⟩
  rw [← hf,ei (by omega),ej (by omega),string_succ r,string_succ r v]
  simp only [show ∀ z, realSegmentComplexString 1 z = {z} by intro z; simp [realSegmentComplexString]]
  ac_rfl
end ExteriorUpperBound

/-- The bound in every degree on the central support of a block. -/
def DualExteriorUpper {n : ℕ} (X : Block ℝ n) (r : ℕ) (c u v : ℂ) : Prop :=
  ∀ (p : ℕ) (a : Fin n → ℂ), DualExteriorSupport X p c a →
    ExteriorUpperBound (List.ofFn a) r p u v

/-- The length-two obstruction for a fixed singleton and trace shift. -/
def DualExteriorDoubleWall (δ : Block ℝ 2) (c u : ℂ) : Prop :=
  ∀ (J : Block ℝ 4), IsSegmentQuotient J δ 1 (by decide) rfl (-(1 : ℝ)/2) →
    ∀ (p : ℕ) (a : Fin 4 → ℂ), DualExteriorSupport J p c a →
      ¬ ({u+1/2-1} + {u+1/2-1} : Multiset ℂ) ≤ (List.ofFn a : Multiset ℂ)

/-- Bounds for a singleton and exclusion of the double value in length two
suffice for all longer centered segments. -/
def RealDualExteriorUpper : Prop :=
  ∀ (δ : Block ℝ 2) (c u v : ℂ),
    (δ.IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock realParameterSystem δ t) →
    DualExteriorUpper δ 1 c u v → DualExteriorDoubleWall δ c u →
    ∀ (k N : ℕ) (J : Block ℝ N) (hn : (k+1)*2 = N), 0 < k →
    IsSegmentQuotient J δ k (by decide) hn (-(k : ℝ)/2) →
    DualExteriorUpper J (k+1) c (u+k/2) (v+k/2)

#check RealDualExteriorUpper

theorem realDualExteriorUpper : RealDualExteriorUpper := by
  intro δ c u v hδ h1 h2 k
  induction k with
  | zero => intro N J hn hk; omega
  | succ k ih =>
    intro N J hn hk hJ
    have hshort : ∃ I : Block ℝ ((k+1)*2),
        IsSegmentQuotient I δ k (by decide) rfl (-(k : ℝ)/2) ∧
        DualExteriorUpper I (k+1) c (u+k/2) (v+k/2) := by
      by_cases h : k = 0
      · subst k
        refine ⟨δ,?_,by simpa using h1⟩
        exact isSegmentQuotient_self_zero δ hδ.1 (by decide) rfl
      obtain ⟨I,hI⟩ := realSegmentQuotientExistence 2 (by decide) δ hδ.1 hδ.2 k (-(k : ℝ)/2)
      exact ⟨I,hI,ih _ I rfl (by omega) hI⟩
    obtain ⟨I,hI,hU⟩ := hshort
    intro p lam hs
    obtain ⟨⟨a,b,x,y,_,hab,hx,hy⟩,⟨d,e,z,t,hde,hzt,hz,ht⟩⟩ :=
      realDualExteriorCuts (n := 1) δ I J hn hδ hI hJ p c lam hs
    refine ExteriorUpperBound.extend (Nat.succ_pos k) hab hzt hde (p := a) (q := b) ?_ ?_ ?_ ?_ ?_
    · have ha (w : ℂ) : w + ((k+1 : ℕ) : ℂ)/2 = w + k/2 + 1/2 := by push_cast; ring
      rw [ha u,ha v]
      exact (hU a x hx).shift (1/2)
    · have hb (w : ℂ) : w + ((k+1 : ℕ) : ℂ)/2 - (k+1 : ℕ) = w + -((k+1 : ℕ) : ℂ)/2 := by ring
      rw [hb u,hb v]
      exact (h1 b y hy).shift _
    · exact (h1 d z hz).shift _
    · have ht' (w : ℂ) : w + ((k+1 : ℕ) : ℂ)/2 - 1 = w + k/2 + -(1/2) := by push_cast; ring
      rw [ht' u,ht' v]
      exact (hU e t ht).shift _
    · intro he
      obtain rfl : k = 0 := by omega
      subst N
      rw [show ((0+1 : ℕ) : ℂ) = 1 by norm_num]
      exact h2 J (by simpa only [Nat.zero_add,Nat.cast_one] using hJ) p lam hs

end Langlands.NormalizedIntertwining.Archimedean
