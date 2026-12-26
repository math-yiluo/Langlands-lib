import Langlands.Stabilization.Local.WeightedReal.ModifiedProduct
import Langlands.Stabilization.Local.WeightedReal.RealLeviCorrectionProof
import Langlands.Stabilization.Local.WeightedReal.CorrectionProductProof

/-! # The real height limit of the comparison primes and the modified product -/

noncomputable section

open CategoryTheory AlgebraicGeometry Classical Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.GMFamily
open Langlands.Stabilization.Local.Weighted SimultaneousTransfer
open Langlands.Endoscopy.Weighted
open scoped CategoryTheory.MonObj ContDiff Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
  {D : LeviChart θ τ} {p : rationalPoints M}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

private theorem comparison_congr {c d : Finset E → StrongDual ℝ a → ℂ}
    (he : ∀ S ∈ parabolics R a, c S = d S) (Q : Finset E) :
    comparisonPrime R a c Q = comparisonPrime R a d Q := by
  have hf (S : Finset E) (Λ : StrongDual ℝ a) : famRestrict R a c S Λ = famRestrict R a d S Λ := by
    unfold famRestrict
    split_ifs with h
    · rw [he _ h.choose_spec.1]
    · rfl
  have h : dPrime R a c Q = dPrime R a d Q := by
    funext Λ
    unfold dPrime
    exact Finset.sum_congr rfl fun S _ => by rw [hf S Λ]
  rw [comparisonPrime, comparisonPrime, h]

private theorem smooth_prime (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {r : a → Finset E → StrongDual ℝ a → ℂ}
    (hr : ∀ H, IsFamily R a (r H))
    (hs : ∀ S ∈ parabolics R a, ContDiff ℝ ∞ (fun z : a × StrongDual ℝ a => r z.1 S z.2))
    {Q : Finset E} (hQ : Q ∈ faces R a) :
    ContDiff ℝ ∞ (fun H => comparisonPrime R a (r H) Q) := by
  have hp (H) := primeExtension R a (r H) hR ha (hr H) Q hQ
  obtain ⟨_, g, hg, hv⟩ := smooth_dPrime_zero (c := r) hs Q (hp 0).1.nonempty
  have he : (fun H => comparisonPrime R a (r H) Q) = g :=
    funext fun H => (hv H _ (hp H).2.2.2).1
  rw [he]
  exact hg

private theorem full_family (C : RealCorrection D p R a)
    (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hline : ∀ β : C.roots, ∃ t : ℝ, (C.tests β).coroot = t • β.val)
    (hg : IndivisibleSystem C.roots (indivisibleRoots C.roots))
    (hr : IndivisibleSystem C.realRoots (indivisibleRoots C.realRoots))
    (hi : IndivisibleSystem ((restrictedRoots a R).erase 0)
      (indivisibleRoots ((restrictedRoots a R).erase 0)))
    (ρ : a → a) (hρ : ρ = C.original ∨ ρ = C.modified ∨ ρ = C.modified - C.original)
    (b : a → ℝ) : IsFamily R a (correctionFamily a ρ b) := by
  have hQ : (∅ : Finset E) ∈ faces R a :=
    mem_faces_iff.mpr ⟨0, zero_mem _, by simp [posSet]⟩
  have hL : faceSpace R a ∅ ∈ leviSpaces R a := Finset.mem_image.mpr ⟨_, hQ, rfl⟩
  have he := RootProduct.face_roots hR ha hQ
  have hf := ((realLeviCorrection C hR ha hline hg hr hi _ hL).2.1 ρ hρ b).1
  rw [he] at hf
  simpa [leviRoots] using hf

theorem modifiedProduct (C : RealCorrection D p R a) : ModifiedProductStatement C := by
  unfold ModifiedProductStatement
  intro T I hR ha hline hg hr hi d c r
  have hf := full_family C hR ha hline hg hr hi
  obtain ⟨_, _, he, hs, _, _⟩ := realCorrectionComparison C hg hr hi
  have hd := hf d (Or.inr (Or.inr rfl))
  constructor
  · intro Q hQ
    have hsm := smooth_prime hR ha (r := r) (fun H => hd (residualBase I H))
      (fun S hS => (hs S hS).1) hQ
    have hcmp (H : a) (hh : H ∈ regularHeights T) :
        comparisonPrime R a (c H) Q = comparisonPrime R a (r H) Q :=
      comparison_congr (fun S hS => (hs S hS).2 H hh) Q
    refine ⟨hsm, hcmp, (hsm.continuous.continuousWithinAt (x := 0)
      (s := regularHeights T)).tendsto.congr' ?_⟩
    exact eventually_nhdsWithin_of_forall fun H hh => (hcmp H hh).symm
  · intro H v hv
    have ho : IsFamily R a (C.arthurFamily H) := hf C.original (Or.inl rfl) (expRootBase H)
    have hm : IsFamily R a (C.mwFamily H) := hf C.modified (Or.inr (Or.inl rfl)) (expRootBase H)
    have hw := (correctionProduct R a C.modified (expRootBase H) v hR ha hm hv).1
    have ho' := (correctionProduct R a C.original (expRootBase H) v hR ha ho hv).2
    have hp := (realProduct R a (familyMul a (C.arthurFamily H) v) (c H) hR ha
      (isFamily_mul ho hv) (hd (expRootBase H))).1
    have hmul : familyMul a (C.mwFamily H) v = familyMul a (familyMul a (C.arthurFamily H) v)
        (c H) := by
      rw [he H]
      funext S Λ
      exact (mul_assoc _ _ _).trans (mul_comm _ _)
    refine hw.symm.trans ((congrArg (familyZeroValue R a) hmul).trans (hp.trans ?_))
    refine Finset.sum_congr rfl fun Q hQ => ?_
    exact (mul_comm _ _).trans (congrArg (comparisonPrime R a (c H) Q * ·) (ho' Q hQ).2)

end Langlands.Stabilization.Local.WeightedReal
