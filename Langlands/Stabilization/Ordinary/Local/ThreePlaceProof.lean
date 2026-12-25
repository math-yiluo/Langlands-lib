import Langlands.Stabilization.Ordinary.Local.ThreePlace
import Mathlib.Tactic.LinearCombination

/-! # The three-place vanishing argument -/

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

/-- Vanishing on the regular loci from the zero sum at three isomorphic places
and oddness under inversion, by averaging over the finite quotient. -/
theorem threePlaceVanishing : ThreePlaceVanishingStatement.{u, v, w} := by
  classical
  intro T R Q _ _ _ _ _ _ _ _ π ρ hπ hsurj hρ A B oA dA iA oB dB S hcl e c he hc hi hS
  have hsum (x y z : T) (r : R) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hr : r ∈ B)
      (hp : π x * π y * π z * ρ r = 1) : e x + e y + e z + c r = 0 := by
    let F : T × T × T × R → ℂ := fun p ↦ e p.1 + e p.2.1 + e p.2.2.1 + c p.2.2.2
    have hF : ContinuousAt F (x, y, z, r) := by
      have hx' := he.continuousAt (oA.mem_nhds hx)
      have hy' := he.continuousAt (oA.mem_nhds hy)
      have hz' := he.continuousAt (oA.mem_nhds hz)
      have hr' := hc.continuousAt (oB.mem_nhds hr)
      exact (((hx'.comp continuousAt_fst).add
        (hy'.comp continuousAt_snd.fst)).add (hz'.comp continuousAt_snd.snd.fst)).add
        (hr'.comp continuousAt_snd.snd.snd)
    have hreg : IsOpen (A ×ˢ A ×ˢ A ×ˢ B) := oA.prod (oA.prod (oA.prod oB))
    have ht : (x, y, z, r) ∈ closure (S ∩ (A ×ˢ A ×ˢ A ×ˢ B)) :=
      hreg.closure_inter ⟨hcl x y z r hp, hx, hy, hz, hr⟩
    apply hF.continuousWithinAt.eq_const_of_mem_closure ht
    rintro ⟨a,b,d,s⟩ ⟨hs, ha,hb,hd,hs'⟩
    exact hS a ha b hb d hd s hs' hs
  have hrep (q : Q) : ∃ x ∈ A, π x = q := by
    obtain ⟨x, hx⟩ := hsurj q
    exact dA.exists_mem_open (hπ.isOpen_preimage {q} (isOpen_discrete _)) ⟨x, hx⟩
  choose a ha hqa using hrep
  obtain ⟨r, hr, hr'⟩ := dB.exists_mem_open (hρ.isOpen_preimage {1} (isOpen_discrete _))
    ⟨1, map_one ρ⟩
  change ρ r = 1 at hr'
  have hshift (x : T) (hx : x ∈ A) (q : Q) :
      (e x + c r) + e (a q) = e (a (π x * q)) := by
    have h := hsum x (a q) (a (π x * q))⁻¹ r hx (ha q) (iA _ (ha _)) hr
      (by rw [map_inv, hqa, hqa, hr', mul_one, mul_inv_cancel])
    linear_combination h - hi (a (π x * q)) (ha _)
  let _ := Fintype.ofFinite Q
  have hconst (x : T) (hx : x ∈ A) : e x + c r = 0 := by
    have h : (∑ q : Q, ((e x + c r) + e (a q))) = ∑ q : Q, e (a q) := by
      simp_rw [hshift x hx]
      exact Equiv.sum_comp (Equiv.mulLeft (π x)) (fun q ↦ e (a q))
    rw [Finset.sum_add_distrib, Finset.sum_const, add_eq_right,
      Finset.card_univ, nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hzero (x : T) (hx : x ∈ A) : e x = 0 := by
    linear_combination (hconst x hx - hconst x⁻¹ (iA x hx) + hi x hx) / 2
  refine ⟨hzero, ?_⟩
  intro s hs
  have h := hsum (a 1) (a 1) (a (ρ s)⁻¹) s (ha _) (ha _) (ha _) hs (by simp [hqa])
  simpa only [hzero _ (ha _), zero_add] using h

end Langlands.Stabilization.Ordinary.Local
