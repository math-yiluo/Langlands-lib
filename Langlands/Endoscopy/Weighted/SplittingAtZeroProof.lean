import Langlands.Endoscopy.Weighted.PrimeSmooth
import Langlands.Endoscopy.Weighted.TwistedWeightLimitProof

/-! # Arthur's splitting formula at zero with an exponential factor (Waldspurger 2009, 4.7(4)) -/

noncomputable section

open scoped Topology ContDiff
open Classical Filter Set

namespace Langlands.Endoscopy.Weighted

open Langlands.NormalizedIntertwining (isOpen_dense_inter)

open GMFamily

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {R : Finset E} {a : Submodule ℝ E}

/-- The product of two `(G, M)`-families is a `(G, M)`-family. -/
theorem isFamily_familyMul {c d : Finset E → StrongDual ℝ a → ℂ} (hc : IsFamily R a c)
    (hd : IsFamily R a d) : IsFamily R a (familyMul a c d) :=
  ⟨fun S hS => (hc.1 S hS).mul (hd.1 S hS), fun S hS S' hS' v hadj Λ hΛ => by
    simp only [familyMul]
    rw [hc.2 S hS S' hS' v hadj Λ hΛ, hd.2 S hS S' hS' v hadj Λ hΛ]⟩

/-- The regular set of the weight is open and dense. -/
theorem isOpen_dense_weightRegular (hR : IsRootSet R) (ha : IsLeviSpace R a) :
    IsOpen (weightRegular R a) ∧ Dense (weightRegular R a) := by
  refine ⟨?_, dense_weightRegular hR ha⟩
  have : weightRegular R a = ⋂ P ∈ parabolics R a, {Λ | theta a P Λ ≠ 0} := by
    ext Λ
    simp [weightRegular]
  rw [this]
  exact isOpen_biInter_finset fun P _ =>
    isOpen_ne_fun (contDiff_theta a P).continuous continuous_const

/-- For an orthogonal set, `d'_Q` of the exponential family of `H` is `d'_Q` of the exponential
family of the constant heights `H_Q`. -/
theorem dPrime_heightFamily_faceHeight (hR : IsRootSet R) {H : Finset E → a}
    (hH : IsOrthogonalHeights R a H) {Q : Finset E} (hQ : Q ∈ faces R a) :
    dPrime R a (heightFamily a H) Q =
      dPrime R a (heightFamily a fun _ => faceHeight R a H Q) Q := by
  have he : ∃ P ∈ parabolics R a, Q ⊆ P := exists_parabolic_of_mem_faces hR hQ
  have hfh : faceHeight R a H Q = H he.choose := by
    rw [faceHeight, dite_eq_left_of_eq_true (eq_true he)]
  rw [dPrime_eq_dPrime_const hR (isFamily_heightFamily_of_orthogonalHeights R a hH)
    he.choose_spec.1 he.choose_spec.2, hfh]
  rfl

/-- **Waldspurger 2009, §4.7, formula (4), Euclidean form.** -/
theorem splittingAtZero : SplittingAtZeroStatement.{u} := by
  intro E _ _ _ R a hR ha c hc H hH
  let d := heightFamily a H
  have hd : IsFamily R a d := isFamily_heightFamily_of_orthogonalHeights R a hH
  obtain ⟨f, hf, hfeq⟩ := smoothExtension R a hR ha _ (isFamily_familyMul hc hd)
  obtain ⟨cQ, hcQs, hcQ⟩ := exists_smooth_cQM hR ha hc
  have hg : ∀ Q, ∃ g : StrongDual ℝ a → ℂ, ContDiff ℝ ∞ g ∧
      (Q ∈ faces R a → ∀ Λ ∈ primeRegular R a Q, g Λ = dPrime R a d Q Λ) := by
    intro Q
    by_cases hQ : Q ∈ faces R a
    · obtain ⟨g, hgs, hgeq⟩ := tendsto_dPrime hR ha hQ hd
      exact ⟨g, hgs, fun _ => hgeq⟩
    · exact ⟨0, contDiff_const, fun h => absurd h hQ⟩
  choose g hgs hgeq using hg
  -- the value of the product family at zero
  have hLHS : familyZeroValue R a (familyMul a c d) = f 0 := by
    have hne : (𝓝[weightRegular R a] (0 : StrongDual ℝ a)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp ((dense_weightRegular hR ha) 0)
    unfold familyZeroValue
    refine Tendsto.limUnder_eq ?_
    exact ((hf.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
      (eventuallyEq_nhdsWithin_of_eqOn fun Λ hΛ => hfeq Λ hΛ)
  -- the values of the Levi families at zero
  have hQval : ∀ Q ∈ faces R a,
      familyZeroValue (leviRoots R Q) a (fun S => c (Q ∪ S)) = cQ Q 0 := by
    intro Q hQ
    have hne : (𝓝[weightRegular (leviRoots R Q) a] (0 : StrongDual ℝ a)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp ((dense_weightRegular (isRootSet_leviRoots hR hQ)
        (isLeviSpace_leviRoots_of_mem_faces hR ha hQ)) 0)
    unfold familyZeroValue
    refine Tendsto.limUnder_eq ?_
    exact (((hcQs Q).continuous.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
      (eventuallyEq_nhdsWithin_of_eqOn fun Λ hΛ => hcQ Q hQ Λ hΛ)
  -- the values of the splitting functions
  have hsplit : ∀ Q ∈ faces R a, splittingFunction R a Q (faceHeight R a H Q) = g Q 0 := by
    intro Q hQ
    have hne : (𝓝[primeRegular R a Q] (0 : StrongDual ℝ a)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp ((isOpen_dense_primeRegular hR ha hQ).2 0)
    unfold splittingFunction
    rw [← dPrime_heightFamily_faceHeight hR hH hQ]
    refine Tendsto.limUnder_eq ?_
    exact (((hgs Q).continuous.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
      (eventuallyEq_nhdsWithin_of_eqOn fun Λ hΛ => hgeq Q hQ Λ hΛ)
  -- the splitting formula on a dense set, and at zero by continuity
  obtain ⟨E₀, h0, hE₀⟩ := splittingFormula.{u} R a hR ha c d hc hd
  let F : StrongDual ℝ a → ℂ := fun Λ => ∑ Q ∈ faces R a, cQ Q Λ * g Q Λ
  have hFc : Continuous F :=
    continuous_finsetSum _ fun Q _ => (hcQs Q).continuous.mul (hgs Q).continuous
  have hG := isOpen_dense_inter (isOpen_dense_inter (isOpen_dense_offFinset E₀ h0)
    (isOpen_dense_weightRegular hR ha))
    (isOpen_dense_biInter (faces R a)
      (fun Q => weightRegular (leviRoots R Q) a ∩ primeRegular R a Q)
      (fun Q hQ => isOpen_dense_inter
        (isOpen_dense_weightRegular (isRootSet_leviRoots hR hQ)
          (isLeviSpace_leviRoots_of_mem_faces hR ha hQ))
        (isOpen_dense_primeRegular hR ha hQ)))
  have hfF : f = F := by
    refine Continuous.ext_on hG.2 hf.continuous hFc ?_
    rintro Λ ⟨⟨h1, h2⟩, h3⟩
    have h3' := Set.mem_iInter₂.mp h3
    rw [hfeq Λ h2, hE₀ Λ h1]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    obtain ⟨h4, h5⟩ := h3' Q hQ
    rw [dPrime_paramProj, ← hcQ Q hQ Λ h4, hgeq Q hQ Λ h5]
  rw [hLHS, hfF]
  exact Finset.sum_congr rfl fun Q hQ => by rw [hQval Q hQ, hsplit Q hQ]

end Langlands.Endoscopy.Weighted
