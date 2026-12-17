import Langlands.Ngo.Counting.InertiaCriterion
import Langlands.Ngo.Counting.UnramifiedComparisonProof

/-! # Counting classes that admit an unramified representative -/

namespace Langlands.Ngo.Counting

open Function GroupTheory Endoscopy.TwistedConjugacy Endoscopy.StableOrbit Endoscopy.LocalDuality

universe u v w r

/-- The finite norm lifts give enough unramified representatives once the
number of cohomology classes is at most the number of torsion twists. -/
theorem inertiaCriterion : InertiaCriterionStatement.{u,v,w,r} := by
  intro Γ _ _ _ _ I _ F hF A _ _ _ ha U ρ hr T _ σ j hj hej hper P _ s φ hs he hp hl
  constructor
  · intro hi
    obtain ⟨e, -, -⟩ := unramifiedComparison Γ I F hF A ha hi ρ hr T σ j hj hej hper P s φ hs he hp hl
    exact (Nat.card_congr e.toEquiv).le
  intro hcard
  let D := ↥(CommGroup.torsion (TwistCoinvariants s))
  have lift (x : D) : ∃ (a : U) (z : Cocycle Γ A), IsLocallyConstant z.val ∧
      (∀ i : I, z.val i.val = 1) ∧ z.val F = a.val ∧ twistClass s (φ (j a)) = x.val := by
    obtain ⟨p, heq⟩ := QuotientGroup.mk'_surjective (twistChange s).range x.val
    change twistClass s p = x.val at heq
    have ht : IsOfFinOrder (twistClass s p) := heq.symm ▸ (CommGroup.mem_torsion _).1 x.property
    obtain ⟨t, n, rfl, hn, hnorm, hperiod⟩ := ((loopNorm T P σ s φ hs he hp hl).1 p).1 ht
    obtain ⟨a, rfl⟩ := hper t n hn hperiod
    have hu : frobeniusNorm ρ a n = 1 := hj (by
      rw [frobeniusNorm_map ρ σ j hej, hnorm, map_one])
    have hv : frobeniusNorm (MulDistribMulAction.toMulEquiv A F) (U.subtype a) n = 1 := by
      rw [← frobeniusNorm_map ρ (MulDistribMulAction.toMulEquiv A F) U.subtype hr a n,
        hu, map_one]
    obtain ⟨z, ⟨hz, hi, hf⟩, -⟩ := (cyclicCocycle Γ I F hF A ha).2 _ a.property n hn hv
    exact ⟨a, z, hz, hi, hf, heq⟩
  choose a z hz hi hf heq using lift
  let f (x : D) := lcClass (z x) (hz x)
  have hinj : Injective f := by
    intro x y h
    obtain ⟨d, hd⟩ := Quotient.exact (congrArg Subtype.val h)
    have hm : d ∈ U := by
      intro i
      have e := hd i.val
      rw [hi, hi, mul_one, eq_comm, inv_mul_eq_one] at e
      exact e.symm
    let b : U := ⟨d, hm⟩
    have hab : a y = b⁻¹ * a x * ρ b := by
      apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hr, ← hf, ← hf]
      exact hd F
    apply Subtype.ext
    rw [← heq, ← heq, hab]
    simp only [map_mul, map_inv, hej, he, twistClass_apply]
    rw [mul_comm (_ : TwistCoinvariants s)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  have hsurj := ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨hinj, le_antisymm (Nat.card_le_card_of_injective f hinj) hcard⟩).2
  intro c hc
  obtain ⟨x, hx⟩ := hsurj (lcClass c hc)
  obtain ⟨d, hd⟩ := Quotient.exact (congrArg Subtype.val hx.symm)
  refine ⟨d, fun i => ?_⟩
  have e := hd i.val
  rw [hi, eq_comm, mul_eq_one_iff_eq_inv, inv_mul_eq_iff_eq_mul] at e
  exact e

end Langlands.Ngo.Counting
