import Langlands.Representation.NormalizedIntertwining.SegmentRunSwapPerm
import Langlands.Representation.NormalizedIntertwining.TemperedStrictHolomorphyProof
import Langlands.Representation.Unramified.UnitaryPrincipalSeriesBlocks
import Langlands.Representation.NormalizedIntertwining.HolomorphyOnInversions
import Langlands.Representation.NormalizedIntertwining.SubblockNormalizedComparison

/-!
# Affine item centres and the refined swap

Affine forms of the item centres and of the refined parameters of an arrangement, used to
restrict presentations along them.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section Affine

variable {m : ℕ} (n k : Fin m → ℕ) {A : List (Fin m × ℕ × ℕ)} (hA : IsArrangement k A)

/-- The constant part of the centre of an item. -/
def arrCentreConst (g : Fin A.length) : ℂ :=
  (((k (A[g]).1 : ℝ) / 2 - (((A[g]).2.1 + (A[g]).2.2 : ℕ) : ℝ) / 2 : ℝ) : ℂ)

/-- The integral coefficients of the item centres in the segment parameters. -/
def arrCentreCoeff (g : Fin A.length) (i : Fin m) : ℤ := if i = (A[g]).1 then 1 else 0

theorem arrCentre_affine (t : Fin m → ℂ) :
    arrCentre (A := A) k t =
      fun g : Fin A.length => arrCentreConst k g + ∑ i, ((arrCentreCoeff g i : ℤ) : ℂ) * t i := by
  funext g
  simp only [arrCentre, arrCentreConst, arrCentreCoeff]
  rw [add_comm]
  congr 1
  simp [Finset.sum_ite_eq']

theorem refinedParameter_arrCentre_affine (t : Fin m → ℂ) :
    refinedParameter (arrShape n hA)
        (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
        (permutedOffsets (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)
          (arrSourceOffsets n k hA)) (arrCentre k t) =
      fun q =>
        let r := ((arrShape n hA).flattenBlockEquiv
          (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA)
            (fun _ => Fin.revPerm))).symm q
        (arrCentreConst k r.1 + ((permutedOffsets (arrShape n hA) (arrRefinement n hA)
          (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) r.1 r.2 : ℝ) : ℂ)) +
          ∑ i, ((arrCentreCoeff r.1 i : ℤ) : ℂ) * t i := by
  funext q
  simp only [refinedParameter, arrCentre_affine (A := A) k t]
  ring

theorem refinedParameter_affine {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
    (v : ∀ g, Fin (S g).length → ℝ) (s : Fin B.length → ℂ) :
    refinedParameter B S v s = fun q =>
      ((v ((B.flattenBlockEquiv S).symm q).1 ((B.flattenBlockEquiv S).symm q).2 : ℝ) : ℂ) +
        ∑ g, ((if g = ((B.flattenBlockEquiv S).symm q).1 then 1 else 0 : ℤ) : ℂ) * s g := by
  funext q
  simp only [refinedParameter]
  rw [add_comm]
  congr 1
  simp [Finset.sum_ite_eq']

end Affine

section Regular

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {m : ℕ} (n k : Fin m → ℕ)
  (π : letI := F.canonicalTopologicalData.topology;
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
  (L R : List (Fin m × ℕ × ℕ)) (x x' : Fin m × ℕ × ℕ)
  (hA : IsArrangement k (L ++ x :: x' :: R))

theorem swap_get_left :
    (L ++ x :: x' :: R)[(⟨L.length, by simp⟩ : Fin (L ++ x :: x' :: R).length)] = x := by
  simp

theorem swap_get_right :
    (L ++ x :: x' :: R)[(⟨L.length + 1, by simp⟩ : Fin (L ++ x :: x' :: R).length)] = x' := by
  simp

set_option maxHeartbeats 2000000 in
/-- The normalized operator of the refined swap of two items of different segments is
holomorphic at the refined parameter of the item centres of some point `t* ∈ ℂ^m`. -/
theorem exists_holomorphic_refinedSwap
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        F.canonicalTopologicalData.IsSquareIntegrable (π i).representation)
    (hne : x.1 ≠ x'.1) :
    ∃ tstar : Fin m → ℂ, IsNormalizedHolomorphicAt F ψ ν
      (refinedPermutation (arrShape n hA)
        (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
        (swapPerm L R x x'))
      (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData (arrShape n hA)
        (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
        (fun g => permutedBlocks ((fun _ => Fin.revPerm) g)
          (arrBlocks F.canonicalTopologicalData n k π hA g)))
      (refinedParameter (arrShape n hA)
        (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
        (permutedOffsets (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)
          (arrSourceOffsets n k hA)) (arrCentre k tstar)) := by
  obtain ⟨C, hC⟩ : ∃ C : Fin ((arrShape n hA).flatten (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))).length → ℂ,
      ∀ j, C j = arrCentreConst k (((arrShape n hA).flattenBlockEquiv (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))).symm j).1 +
        (((permutedOffsets (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)
      (arrSourceOffsets n k hA)) (((arrShape n hA).flattenBlockEquiv (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))).symm j).1
          (((arrShape n hA).flattenBlockEquiv (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))).symm j).2 : ℝ) : ℂ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Rb, hRb⟩ : ∃ Rb : ℝ, Rb = 1 + ∑ ij : Fin ((arrShape n hA).flatten (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))).length ×
      Fin ((arrShape n hA).flatten (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))).length, |(C ij.1 - C ij.2).re| := ⟨_, rfl⟩
  refine ⟨fun i => if i = x.1 then (Rb : ℂ) else 0, ?_⟩
  have hsum (g : Fin (L ++ x :: x' :: R).length) :
      ∑ i, ((arrCentreCoeff g i : ℤ) : ℂ) * (if i = x.1 then (Rb : ℂ) else 0) =
        ((arrCentreCoeff g x.1 : ℤ) : ℂ) * (Rb : ℂ) := by
    rw [Finset.sum_eq_single x.1]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hval (j : Fin ((arrShape n hA).flatten (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))).length) :
      refinedParameter (arrShape n hA) (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)) (permutedOffsets (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)
      (arrSourceOffsets n k hA))
        (arrCentre k (fun i => if i = x.1 then (Rb : ℂ) else 0)) j =
        C j + ((arrCentreCoeff (((arrShape n hA).flattenBlockEquiv (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))).symm j).1 x.1 : ℤ) : ℂ) *
          (Rb : ℂ) := by
    rw [refinedParameter_arrCentre_affine n k hA]
    dsimp only
    rw [hsum, hC]
  refine (temperedStrictHolomorphy.{uF, uV} p F ψ ν _ ((arrShape n hA).flatten (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))) _
    (fun j => ?_) (refinedPermutation (arrShape n hA) (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm)) (swapPerm L R x x')) _ ?_).1
  · exact ⟨(hπ _).1, (hπ _).2.1,
      Unramified.isTempered_of_isSquareIntegrable F F.canonicalTopologicalData (hπ _).2.2⟩
  · rintro ⟨a, b⟩ hab
    obtain ⟨q, rfl⟩ := ((arrShape n hA).flattenBlockEquiv (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))).surjective a
    obtain ⟨q', rfl⟩ := ((arrShape n hA).flattenBlockEquiv (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))).surjective b
    have hmem := (mem_refinedPermutationInversions_iff (arrShape n hA) (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))
      (swapPerm L R x x') q q').mp hab
    have hswap : swapPerm L R x x' =
        Equiv.swap (⟨L.length, by simp⟩ : Fin (L ++ x :: x' :: R).length)
          ⟨L.length + 1, by simp⟩ := rfl
    rw [hswap, permutationInversions_swap_adjacent (by simp)] at hmem
    simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨hq, hq'⟩ := hmem
    rw [hval, hval]
    simp only [Equiv.symm_apply_apply, hq, hq']
    have h1 : arrCentreCoeff (A := L ++ x :: x' :: R)
        (⟨L.length, by simp⟩ : Fin (L ++ x :: x' :: R).length) x.1 = 1 := by
      simp [arrCentreCoeff]
    have h2 : arrCentreCoeff (A := L ++ x :: x' :: R)
        (⟨L.length + 1, by simp⟩ : Fin (L ++ x :: x' :: R).length) x.1 = 0 := by
      simp [arrCentreCoeff, hne]
    rw [h1, h2]
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun ij : Fin ((arrShape n hA).flatten (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))).length ×
        Fin ((arrShape n hA).flatten (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))).length => |(C ij.1 - C ij.2).re|)
      (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (((arrShape n hA).flattenBlockEquiv (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))) q,
        ((arrShape n hA).flattenBlockEquiv (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))) q'))
    have hneg := neg_abs_le (C (((arrShape n hA).flattenBlockEquiv (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))) q) -
      C (((arrShape n hA).flattenBlockEquiv (blockDiagonalRefinement (arrShape n hA) (arrRefinement n hA) (fun _ => Fin.revPerm))) q')).re
    simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero, Complex.sub_re,
      Complex.add_re, Complex.ofReal_re] at hle hneg hRb ⊢
    linarith

end Regular

section Hmove

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {N : ℕ} {B : BlockShape N} {S : BlockRefinement B}
  {J : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
  {δ : ∀ i, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S i)}
  {v : ∀ i, Fin (S i).length → ℝ}

/-- The comparison of normalized operators on subblocks, for the restriction of a full
presentation `P₀` along the refined parameters. -/
theorem refinedSubblock_cleared_eq_of_full
    (hδ : ∀ i j, letI := F.canonicalTopologicalData.topology; IsAdmissible (δ i j).representation)
    (hPair : HasRefinedPairPolynomials.{uF, uV} F ψ ν B S J δ v)
    (ι : ∀ i, letI := F.canonicalTopologicalData.topology
      (J i).representation.IntertwiningMap
        (F.canonicalTopologicalData.twistedProductInduced (S i) (δ i) (v i)).representation)
    (σ : Equiv.Perm (Fin B.length))
    (Q : RationalFamily J (permutedBlocks σ J) id (permutedParameter σ))
    (hQ : IsNormalizedPresentation F ψ ν σ J Q)
    (P₀ : RationalFamily (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ)
      (permutedBlocks (refinedPermutation B S σ)
        (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ)) id
      (permutedParameter (refinedPermutation B S σ)))
    (hP₀ : IsNormalizedPresentation F ψ ν (refinedPermutation B S σ)
      (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ) P₀)
    (s₀ : Fin B.length → ℂ) (hP₀reg : P₀.IsRegularAt (refinedParameter B S v s₀)) :
    let T := F.canonicalTopologicalData
    let Y : Blocks.{uF, max uF uV} T B := fun i => T.twistedProductInduced (S i) (δ i) (v i)
    ∃ a b : RegularFunction T (Fin B.length), (∀ s, regularEval T a s ≠ 0) ∧
      (∀ s, regularEval T b s ≠ 0) ∧ ∀ s (f : induced T B J s),
        (regularEval T a s * P₀.denAt (refinedParameter B S v s)) •
            refinementTargetEquiv T B S σ Y δ v s (fun _ => Iso.refl _)
              (inducedBlockMap (B := permutedShape B σ) (π := permutedBlocks σ J)
                (π' := permutedBlocks σ Y) (fun i => ι (σ⁻¹ i)) (permutedParameter σ s)
                (Q.num s f)) =
          (regularEval T b s * Q.denAt s) •
            P₀.num (refinedParameter B S v s)
              (refinementSourceEquiv T B S Y δ v s (fun _ => Iso.refl _)
                (inducedBlockMap (T := T) (B := B) (π := J) (π' := Y) ι s f)) := by
  intro T Y
  have hθ := refinedParameter_affine B S v
  let P := P₀.affineRestrict (refinedParameter B S v) _ _ hθ ⟨s₀, hP₀reg⟩
  have hP : IsRestrictedPresentation
      (IsNormalizedPresentation F ψ ν (refinedPermutation B S σ)
        (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ))
      (refinedParameter B S v) P :=
    ⟨P₀, hP₀, P₀.isRestrictionOf_affineRestrict _ _ _ hθ ⟨s₀, hP₀reg⟩⟩
  obtain ⟨a, b, ha, hb, h⟩ :=
    refinedSubblock_cleared_eq_of_pairs.{uF, uV} hδ hPair ι σ Q hQ P hP
  refine ⟨a, b, ha, hb, fun s f => ?_⟩
  have hden : P.denAt s = P₀.denAt (refinedParameter B S v s) :=
    P₀.denAt_affineRestrict _ _ _ hθ ⟨s₀, hP₀reg⟩ s
  rw [← hden]
  exact h s f

end Hmove

end Langlands.NormalizedIntertwining
