import Langlands.Stabilization.Ordinary.Local.StableOrbitalMatching
import Langlands.Endoscopy.Weighted.OrbitalGermProof

/-! # Stable projection through the normalized regular rows -/

open Filter Langlands.Global Langlands.Endoscopy.Global
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false

universe s

namespace Langlands.Stabilization.Ordinary.Local

variable {F : Type} [Field F] [NumberField F] {v : Place F} {H : LocalTestData v}
  (μ : H.Measures) (hc : μ.Converges) (R : ∀ i x, H.Representatives i x)

/-- Normalize each ordinary summand first, then restore the common weight. -/
theorem stableRows_row (k : (stableRows μ hc R).regular) :
    (stableRows μ hc R).row k = (μ.stableTests hc R).orbital k.val := by
  change Finsupp.linearCombination ℂ (μ.normalized hc)
    (∑ r ∈ (R k.val.1 k.val.2).reps, Finsupp.single (Sigma.mk k.val.1 r)
      ((H.weight k.val.1 k.val.2 : ℂ) / (H.weight k.val.1 r : ℂ))) =
    (H.weight k.val.1 k.val.2 : ℂ) •
      ∑ r ∈ (R k.val.1 k.val.2).reps, μ.classical hc ⟨k.val.1, r⟩
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hn := Complex.ofReal_ne_zero.mpr (H.weight_pos k.val.1 r).ne'
  rw [Finsupp.linearCombination_single, LocalTestData.Measures.normalized, smul_smul]
  exact congrArg (fun z : ℂ => z • μ.classical hc ⟨k.val.1, r⟩) (div_mul_cancel₀ _ hn)

/-- Nonzero coefficients can occur only on the given geometric class. -/
theorem stableRows_support (Y : Type s) (p : H.Index → Y)
    (hp : ∀ i (x y : H.Reg i), geometricConjugate (CategoryTheory.Iso.refl (H.C i).G)
      x.val y.val → p ⟨i, y⟩ = p ⟨i, x⟩)
    (k : (stableRows μ hc R).regular) (z : H.Index)
    (hz : z ∈ ((stableRows μ hc R).coeff k).support) : p z = p k.val := by
  classical
  have h := Finsupp.mem_support_iff.mp hz
  change (∑ r ∈ (R k.val.1 k.val.2).reps, Finsupp.single (Sigma.mk k.val.1 r)
    ((H.weight k.val.1 k.val.2 : ℂ) / (H.weight k.val.1 r : ℂ))) z ≠ 0 at h
  rw [Finsupp.finsetSum_apply] at h
  obtain ⟨r, hr, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have he : Sigma.mk k.val.1 r = z := by
    by_contra hne
    exact hn (Finsupp.single_eq_of_ne (Ne.symm hne))
  rw [← he]
  exact hp _ _ _ ((R k.val.1 k.val.2).stable r hr)

theorem stableOrbitalMatching : StableOrbitalMatchingStatement.{s} := by
  intro F _ _ v H μ hc R A B m
  have hd : m.Determines := by
    intro f hf
    exact (Submodule.mem_iInf _).mpr fun i => LinearMap.mem_ker.mpr (hf ⟨i, Set.mem_univ i⟩)
  have hdet (E : Filter H.Index) : Detects B E m.regular := by
    intro f hf
    exact hf.mono fun i hi => hi (Set.mem_univ i)
  have hex : m.ExistsMatches := fun f =>
    ⟨f, fun k => (LinearMap.congr_fun (stableRows_row μ hc R k) f).symm⟩
  obtain ⟨T, hT, huniq⟩ := transferDescent A B m hex hd
  have he (f : H.Test) : T (A.classOf f) = B.classOf f := by
    apply hd.eq_of_eval_eq
    intro k
    exact (hT f k).trans (LinearMap.congr_fun (stableRows_row μ hc R k) f)
  refine ⟨hd, hdet, T, hT, huniq, he, ?_, ?_⟩
  · intro y
    obtain ⟨f, rfl⟩ := B.kernel.mkQ_surjective y
    exact ⟨A.classOf f, he f⟩
  intro Y p hp
  have hs := stableRows_support μ hc R Y p hp
  refine ⟨hs, ?_⟩
  intro E L
  have hnear : RowsNear m L L := by
    intro U hU
    obtain ⟨W, hW, hw⟩ := mem_comap.mp hU
    apply mem_comap.mpr
    refine ⟨W, hW, ?_⟩
    intro i hi hi' z hz
    apply hw
    exact Set.mem_preimage.mpr ((hs ⟨i, hi'⟩ z hz).symm ▸ (Set.mem_preimage.mp hi))
  refine ⟨hnear, ?_, ?_⟩
  · rintro _ ⟨δ, hδ, rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro f hf
    exact (Submodule.mem_dualAnnihilator δ).mp hδ _ (hnear.transfer_vanishing hT (hdet L) hf)
  · intro _ g h hg hh
    obtain ⟨U, hU, hcomm⟩ := (transferGerm A B m T hT L L hnear (hdet L)).2 g h hg hh
    change ∀ δ ∈ regularSpan B (U ∩ Set.univ), _ at hcomm
    rw [Set.inter_univ] at hcomm
    exact ⟨U, hU, hcomm⟩

end Langlands.Stabilization.Ordinary.Local
