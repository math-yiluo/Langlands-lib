import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorProjection
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorUpper

/-! # Isolation of the top singleton and the remaining segment -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.GeneralLinear Langlands.RealReductive

namespace ExteriorUpperBound

theorem string_le (r : ℕ) (u : ℂ) (z : ℂ) (hz : z ∈ realSegmentComplexString r u) :
    z.re ≤ u.re := by
  induction r generalizing u with
  | zero => simp [realSegmentComplexString] at hz
  | succ r ih =>
    rw [string_succ,Multiset.mem_add,Multiset.mem_singleton] at hz
    rcases hz with rfl | h
    · exact le_rfl
    have ht := ih _ h
    simp only [Complex.sub_re,Complex.one_re] at ht
    linarith

/-- Removing the leading value of the first block leaves a bound one step
lower for the second block. -/
theorem isolate {x y : Multiset ℂ} {p q r : ℕ} {u v w : ℂ}
    (hx : ExteriorUpperBound x 1 p u v) (hy : ExteriorUpperBound y r q (u-1) w)
    (hgap : v.re ≤ u.re-2) (hdeg : p+q = 1+r)
    (he : x+y = realSegmentComplexString (r+1) (u-1) + realSegmentComplexString (r+1) v) :
    p = 1 ∧ q = r ∧ x = realSegmentComplexString 1 (u-1) + realSegmentComplexString 1 v ∧
      y = realSegmentComplexString r (u-1-1) + realSegmentComplexString r w := by
  rw [string_succ r (u-1),add_assoc] at he
  let m := realSegmentComplexString r (u-1-1) + realSegmentComplexString (r+1) v
  have hm (z : ℂ) (hz : z ∈ m) : z.re ≤ u.re-2 := by
    rcases Multiset.mem_add.mp hz with h|h
    · have hle := string_le _ _ z h
      simp only [Complex.sub_re,Complex.one_re] at hle
      linarith
    · exact (string_le _ _ z h).trans hgap
  obtain ⟨⟨t,ht,_⟩,hp,ex⟩ := hx.2 (by
    intro z hz
    have hz' : z ∈ ({u-1} : Multiset ℂ) + m := he ▸ Multiset.mem_add.mpr (Or.inl hz)
    rw [Multiset.mem_add,Multiset.mem_singleton] at hz'
    rcases hz' with rfl | h
    · simp
    · linarith [hm z h])
  have ht' : t+y = m := by
    apply add_left_cancel (a := ({u-1} : Multiset ℂ))
    rw [← add_assoc,← ht]
    exact he
  obtain ⟨_,hq,ey⟩ := hy.2 (by
    intro z hz
    have h := hm z (ht' ▸ Multiset.mem_add.mpr (Or.inr hz))
    simp only [Complex.sub_re,Complex.one_re]
    linarith)
  exact ⟨by omega,by omega,ex (by omega),ey (by omega)⟩

private theorem char_eq {n : ℕ} {x a : Fin n → ℂ} {s u v : ℂ} {r : ℕ}
    (ha : (List.ofFn a : Multiset ℂ) = realSegmentComplexString r (u-1) + realSegmentComplexString r v)
    (hx : realDiagonalShiftedSupport x s = realSegmentComplexString r (u+s-1) +
      realSegmentComplexString r (v+s)) : dualExteriorCharacter x = dualExteriorCharacter a := by
  have he : realDiagonalShiftedSupport x s = realDiagonalShiftedSupport a s := by
    rw [hx,realDiagonalShiftedSupport,ha,Multiset.map_add,string_shift,string_shift,sub_add_eq_add_sub]
  rw [realDiagonalShiftedSupport,realDiagonalShiftedSupport,
    Multiset.map_eq_map (fun _ _ h => add_right_cancel h)] at he
  exact (realPairedNormalizedCharacter_eq_iff (Equiv.refl _) (fun _ => rfl) x a).mpr
    (Multiset.coe_eq_coe.mp he)
end ExteriorUpperBound

/-- Isolation in either order from the upper bounds of the two blocks and the
moved strings describing the target characters. -/
def RealDualExteriorIsolation : Prop :=
  ∀ {N : ℕ} {B : BlockShape N} (π : Blocks ℝ B) (s : Fin B.length → ℂ)
    (i j : Fin B.length) (r : ℕ) (c u v u' v' : ℂ)
    (a : Fin (B.size i) → ℂ) (b : Fin (B.size j) → ℂ) (lam : Fin N → ℂ),
    DualExteriorUpper (π i) 1 c u v → DualExteriorUpper (π j) r c u' v' →
    v.re ≤ u.re-2 → u'+s j = u+s i-1 →
    (List.ofFn a : Multiset ℂ) = realSegmentComplexString 1 (u-1) + realSegmentComplexString 1 v →
    (List.ofFn b : Multiset ℂ) = realSegmentComplexString r (u'-1) + realSegmentComplexString r v' →
    (List.ofFn lam : Multiset ℂ) = realSegmentComplexString (r+1) (u+s i-1) +
      realSegmentComplexString (r+1) (v+s i) →
    DualExteriorIsolation π s 1 r c i j a b lam ∧ DualExteriorIsolation π s r 1 c j i b a lam

#check RealDualExteriorIsolation

theorem realDualExteriorIsolation : RealDualExteriorIsolation := by
  intro N B π s i j r c u v u' v' a b lam hi hj hgap hs ha hb hlam
  have h : DualExteriorIsolation π s 1 r c i j a b lam := by
    intro p q hdeg x y he hx hy
    have hx' := (hi p x hx).shift (s i)
    have hy' := (hj q y hy).shift (s j)
    rw [hs] at hy'
    obtain ⟨hp,hq,ex,ey⟩ := hx'.isolate hy' (by simp only [Complex.add_re]; linarith)
      hdeg (he.trans hlam)
    rw [← hs] at ey
    exact ⟨hp,hq,ExteriorUpperBound.char_eq ha (s := s i) ex,
      ExteriorUpperBound.char_eq hb (s := s j) ey⟩
  refine ⟨h,?_⟩
  intro q p hdeg y x he hy hx
  rw [add_comm] at he
  obtain ⟨hp,hq,ex,ey⟩ := h p q (by omega) x y he hx hy
  exact ⟨hq,hp,ey,ex⟩

end Langlands.NormalizedIntertwining.Archimedean
