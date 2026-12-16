import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorLeading

/-! # Upper exponents retained in exterior degrees zero and one -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.RealReductive Langlands.LocalFactor.Archimedean
open ExteriorUpperBound SingleTranslation
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem top_present {l : Multiset ℂ} {p r : ℕ} {u v : ℂ}
    (h : ExteriorUpperBound l r p u v) (hp : p < r) : u ∈ l := by
  by_contra hn
  apply hp.not_ge
  exact (h.2 (fun z hz => (h.1 z hz).resolve_left (fun e => hn (e ▸ hz)))).2.1

/-- All but the last position of the upper string occur, counted with
multiplicity, at every supported parameter in exterior degree at most one. -/
def RealDualExteriorPrefix : Prop :=
  ∀ (δ : Block ℝ 2) (d : ComplexCharacterData) (c : ℂ),
    δ.IsIrreducibleAdmissible → (∃ t, IsDiscreteSeriesBlock realParameterSystem δ t) →
    IsRealLanglandsParameter δ [.induced d] → 2 ≤ d.weight →
    ∀ (k N : ℕ) (J : Block ℝ N) (hn : (k+1)*2 = N),
    IsSegmentQuotient J δ k (by decide) hn (-(k : ℝ)/2) →
    ∀ p (a : Fin N → ℂ), p ≤ 1 → DualExteriorSupport J p c a →
    realSegmentComplexString k (d.exponent+d.weight/2+c+k/2) ≤ (List.ofFn a : Multiset ℂ)

#check RealDualExteriorPrefix

theorem realDualExteriorPrefix : RealDualExteriorPrefix := by
  intro δ d c hδ hds hd hw k
  let u := d.exponent+d.weight/2+c
  let v := d.exponent-d.weight/2+c
  induction k with
  | zero =>
    intro N J hn hJ p a hp ha
    simp [realSegmentComplexString]
  | succ k ih =>
    intro N J hn hJ p a hp ha
    have hs : ∃ I : Block ℝ ((k+1)*2), IsSegmentQuotient I δ k (by decide) rfl (-(k : ℝ)/2) ∧
        DualExteriorUpper I (k+1) c (u+k/2) (v+k/2) := by
      by_cases h : k = 0
      · subst k
        refine ⟨δ,isSegmentQuotient_self_zero δ hδ (by decide) rfl,?_⟩
        rw [Nat.cast_zero,zero_div,add_zero,add_zero]
        exact realDualExteriorSingleton δ d c hδ hds hd hw
      obtain ⟨I,hI⟩ := realSegmentQuotientExistence 2 (by decide) δ hδ hds k (-(k : ℝ)/2)
      exact ⟨I,hI,realDualExteriorSegment δ d c hδ hds hd hw k _ I rfl (by omega) hI⟩
    obtain ⟨I,hI,hU⟩ := hs
    obtain ⟨b,q,x,y,hq,he,hx,hy⟩ :=
      (realDualExteriorCuts (n := 1) δ I J hn ⟨hδ,hds⟩ hI hJ p c a ha).2
    let z := u + ((k+1 : ℕ) : ℂ)/2
    have htop : z ∈ (List.ofFn a : Multiset ℂ) := top_present
      (realDualExteriorSegment δ d c hδ hds hd hw _ _ J hn (by omega) hJ p a ha) (by omega)
    have hz : z - 1 = u + k/2 + -(1/2) := by unfold z; push_cast; ring
    rw [← he,Multiset.mem_add] at htop
    have hx' : z ∈ realDiagonalShiftedSupport x (((k+1 : ℕ) : ℂ)/2) := by
      refine htop.resolve_right (fun hm => ?_)
      have hr := ((hU q y hy).shift (-(1/2))).1 z hm
      rw [← hz] at hr
      rcases hr with hh | hh
      · have hh' := congrArg Complex.re hh
        simp only [Complex.sub_re,Complex.one_re] at hh'
        linarith
      · simp only [Complex.sub_re,Complex.one_re] at hh
        linarith
    have hy' := Multiset.map_le_map (f := fun w : ℂ => w + -(1/2))
      (ih _ I rfl hI q y (by omega) hy)
    rw [string_shift] at hy'
    change realSegmentComplexString (k+1) z ≤ _
    rw [← he,string_succ,hz]
    exact add_le_add (Multiset.singleton_le.mpr hx') hy'

end Langlands.NormalizedIntertwining.Archimedean
