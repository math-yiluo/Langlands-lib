import Langlands.Representation.Archimedean.HarishChandraCoordinateConormal

/-! # An elliptic completion of the conormal operator -/

noncomputable section

open Langlands.Analysis Langlands.Geometry.Manifold Langlands.HarmonicAnalysis MeasureTheory Module
open scoped ContDiff Distributions Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

local notation "𝔤" => GroupLieAlgebra I G

variable {d : ℕ}
local notation "F" => EuclideanSpace ℝ (Fin d)

private def powerWord (r : ℕ) : MonoidAlgebra ℂ (FreeMonoid (Fin 1)) :=
  MonoidAlgebra.single (FreeMonoid.ofList (List.replicate r 0)) 1

private theorem length_of_mem_powerWord_support (r : ℕ)
    (w : FreeMonoid (Fin 1)) (hw : w ∈ (powerWord r).coeff.support) : w.length = r := by
  have hw' := Finsupp.support_single_subset (by simpa only [powerWord, MonoidAlgebra.coeff_single]
    using hw)
  rw [Finset.mem_singleton.mp hw']
  simp [FreeMonoid.length]

/-- The coordinate operator obtained by applying one conjugation field `r` times. -/
def coordinateConjugationPowerOperator (e : OpenPartialHomeomorph F G)
    (X : 𝔤) (r : ℕ) : CoordinateScalarOperator F d r :=
  wordCoordinateOperator (d := d) (fun _ ↦ coordinateConjugationField I e X) (powerWord r) r

theorem contDiffOn_coordinateConjugationPowerOperator (e : OpenPartialHomeomorph F G)
    (he : ContMDiffOn 𝓘(ℝ, F) I ∞ e e.source)
    (hs : ContMDiffOn I 𝓘(ℝ, F) ∞ e.symm e.target)
    (X : 𝔤) (r : ℕ) (k : Fin (r + 1)) (w : Fin k.val → Fin d) :
    ContDiffOn ℝ ∞ ((coordinateConjugationPowerOperator (d := d) I e X r).coefficient k w)
      e.source :=
  contDiffOn_wordCoordinateOperator (d := d)
    (V := fun _ ↦ coordinateConjugationField I e X) e.open_source
    (fun _ ↦ contDiffOn_coordinateConjugationField I e he hs X) (powerWord r) k w

omit [LieGroup I ∞ G] in
theorem coordinateConjugationPowerOperator_principalSymbol (e : OpenPartialHomeomorph F G)
    (X : 𝔤) (r : ℕ) (p : F) (ξ : F →L[ℝ] ℝ) :
    (coordinateConjugationPowerOperator (d := d) I e X r).principalSymbol p ξ =
      (ξ (coordinateConjugationField I e X p) : ℂ) ^ r := by
  change (wordCoordinateOperator (d := d) (fun _ ↦ coordinateConjugationField I e X)
    (powerWord r) r).principalSymbol p ξ = _
  rw [wordCoordinateOperator_principalSymbol _ _ (length_of_mem_powerWord_support r) p ξ]
  simp [powerWord, MonoidAlgebra.lift_single, FreeMonoid.lift_ofList]

omit [LieGroup I ∞ G] in
/-- On tests the power operator acts by the corresponding iterated field derivative. -/
theorem coordinateConjugationPowerOperator_action (e : OpenPartialHomeomorph F G)
    (X : 𝔤) (r : ℕ) {Ω : TopologicalSpace.Opens F}
    (hV : ContDiffOn ℝ ∞ (coordinateConjugationField I e X) Ω)
    (f : 𝓓(Ω, ℂ)) {p : F} (hp : p ∈ Ω) :
    (coordinateConjugationPowerOperator (d := d) I e X r).action f p =
      ((smoothVectorFieldDerivativeTest hV : 𝓓(Ω, ℂ) → 𝓓(Ω, ℂ))^[r] f) p := by
  let B : 𝓓(Ω, ℂ) → 𝓓(Ω, ℂ) := smoothVectorFieldDerivativeTest hV
  let A (w : List (Fin 1)) (x : F) := (B^[w.length] f) x
  have hA0 (x : F) (_ : x ∈ Ω) : A [] x = f x := rfl
  have hAs (i : Fin 1) (w : List (Fin 1)) (x : F) (_ : x ∈ Ω) :
      A (i :: w) x = fderiv ℝ (A w) x (coordinateConjugationField I e X x) := by
    simp only [A, List.length_cons, Function.iterate_succ_apply', B,
      smoothVectorFieldDerivativeTest_apply]
  change (wordCoordinateOperator (d := d) (fun _ ↦ coordinateConjugationField I e X)
    (powerWord r) r).action f p = _
  rw [wordCoordinateOperator_action Ω.isOpen (fun _ ↦ hV) f.contDiff.contDiffOn A hA0 hAs
    (powerWord r) (fun w hw ↦ (length_of_mem_powerWord_support r w hw).le) hp]
  simp [powerWord, A, B]

variable [FiniteDimensional ℝ E]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔟" => Module.finBasis ℝ 𝔤
local notation "order" => (Nat.factorial (finrank ℝ 𝔤) * 2)

/-- Add even powers of the basis conjugation fields to the central conormal operator
and subtract the scalar `c` in order zero. -/
def harishChandraEllipticCoordinateOperator (e : OpenPartialHomeomorph F G)
    (hG : IsHarishChandraClass (G := G) I) (c : ℂ) : CoordinateScalarOperator F d order where
  basis := (harishChandraCoordinateOperator (d := d) I e hG).basis
  coefficient k w p :=
    (harishChandraCoordinateOperator (d := d) I e hG).coefficient k w p +
      (∑ i, (coordinateConjugationPowerOperator (d := d) I e ((𝔟) i) order).coefficient k w p) -
        (if k = 0 then c else 0)

theorem contDiffOn_harishChandraEllipticCoordinateOperator (e : OpenPartialHomeomorph F G)
    (he : ContMDiffOn 𝓘(ℝ, F) I ∞ e e.source)
    (hs : ContMDiffOn I 𝓘(ℝ, F) ∞ e.symm e.target)
    (hG : IsHarishChandraClass (G := G) I) (c : ℂ)
    (k : Fin (order + 1)) (w : Fin k.val → Fin d) :
    ContDiffOn ℝ ∞ ((harishChandraEllipticCoordinateOperator (d := d) I e hG c).coefficient k w)
      e.source := by
  exact ((contDiffOn_harishChandraCoordinateOperator I e he hs hG k w).add
    (ContDiffOn.sum fun i _ ↦
      contDiffOn_coordinateConjugationPowerOperator I e he hs ((𝔟) i) order k w)).sub
        contDiffOn_const

theorem harishChandraEllipticCoordinateOperator_action (e : OpenPartialHomeomorph F G)
    (hG : IsHarishChandraClass (G := G) I) (c : ℂ) (u : F → ℂ) (p : F) :
    (harishChandraEllipticCoordinateOperator (d := d) I e hG c).action u p =
      (harishChandraCoordinateOperator (d := d) I e hG).action u p +
        (∑ i, (coordinateConjugationPowerOperator (d := d) I e ((𝔟) i) order).action u p) -
          c * u p := by
  let D := harishChandraCoordinateOperator (d := d) I e hG
  let Q (i : Fin (finrank ℝ 𝔤)) := coordinateConjugationPowerOperator (d := d) I e ((𝔟) i) order
  let derivative (k : Fin (order + 1)) (w : Fin k.val → Fin d) :=
    iteratedFDeriv ℝ k.val u p (fun j ↦ D.basis (w j))
  have hz : (∑ k, ∑ w, (if k = 0 then c else 0) * derivative k w) = c * u p := by
    rw [Finset.sum_eq_single (0 : Fin (order + 1))]
    · simp [derivative, iteratedFDeriv_zero_apply]
    · intro k _ hk
      simp [hk]
    · simp
  change (∑ k, ∑ w, (D.coefficient k w p + (∑ i, (Q i).coefficient k w p) -
    (if k = 0 then c else 0)) * derivative k w) =
      (∑ k, ∑ w, D.coefficient k w p * derivative k w) +
        (∑ i, ∑ k, ∑ w, (Q i).coefficient k w p * derivative k w) - c * u p
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul, hz]
  congr 2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

theorem harishChandraEllipticCoordinateOperator_principalSymbol (e : OpenPartialHomeomorph F G)
    (hG : IsHarishChandraClass (G := G) I) (c : ℂ) (p : F) (ξ : F →L[ℝ] ℝ) :
    (harishChandraEllipticCoordinateOperator (d := d) I e hG c).principalSymbol p ξ =
      (harishChandraCoordinateOperator (d := d) I e hG).principalSymbol p ξ +
        ∑ i, (ξ (coordinateConjugationField I e ((𝔟) i) p) : ℂ) ^ order := by
  simp_rw [← coordinateConjugationPowerOperator_principalSymbol I e _ order p ξ]
  have horder : order ≠ 0 := (Nat.mul_pos (Nat.factorial_pos _) (by decide)).ne'
  have hlast : Fin.last order ≠ 0 := by
    intro h
    exact horder (congrArg Fin.val h)
  let D := harishChandraCoordinateOperator (d := d) I e hG
  let Q (i : Fin (finrank ℝ 𝔤)) := coordinateConjugationPowerOperator (d := d) I e ((𝔟) i) order
  let m (w : Fin order → Fin d) := ∏ j, (ξ (D.basis (w j)) : ℂ)
  change (∑ w, (D.coefficient (Fin.last order) w p +
    (∑ i, (Q i).coefficient (Fin.last order) w p) - (if Fin.last order = 0 then c else 0)) * m w) =
      (∑ w, D.coefficient (Fin.last order) w p * m w) +
        ∑ i, ∑ w, (Q i).coefficient (Fin.last order) w p * m w
  simp only [ite_eq_right hlast, sub_zero, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  exact congrArg (_ + ·) Finset.sum_comm

private theorem exists_coordinateConjugationField_finBasis_ne_zero
    (e : OpenPartialHomeomorph F G) (p : F) (ξ : F →L[ℝ] ℝ)
    (hξ : ¬ IsCoordinateConormalToConjugation I e p ξ) :
    ∃ i, ξ (coordinateConjugationField I e ((𝔟) i) p) ≠ 0 := by
  by_contra! h
  apply hξ
  let frame : E →L[ℝ] F := coordinateLeftRegularFrame I e p
  let L : E →ₗ[ℝ] ℝ := ξ.toLinearMap.comp
    (frame.toLinearMap.comp (conjugationDifference I (e p)⁻¹))
  have hL : L = 0 := (𝔟).ext fun i ↦ by
    change ξ (coordinateLeftRegularFrame I e p (conjugationDifference I (e p)⁻¹ ((𝔟) i))) = 0
    rw [← coordinateConjugationField_eq_leftRegularFrame I e]
    exact h i
  intro X
  rw [coordinateConjugationField_eq_leftRegularFrame I e X p]
  change L X = 0
  rw [hL, LinearMap.zero_apply]

variable [I.Boundaryless] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- On the regular part of a smooth Euclidean chart the completed operator is elliptic. -/
theorem isEllipticOn_harishChandraEllipticCoordinateOperator (e : OpenPartialHomeomorph F G)
    (he : ContMDiffOn 𝓘(ℝ, F) I ∞ e e.source)
    (hs : ContMDiffOn I 𝓘(ℝ, F) ∞ e.symm e.target)
    (hG : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure] (c : ℂ) :
    (harishChandraEllipticCoordinateOperator (d := d) I e hG c).IsEllipticOn
      {p | p ∈ e.source ∧ IsHarishChandraRegular I (e p)} := by
  intro p hp ξ hξ hzero
  have hnonneg (i : Fin (finrank ℝ 𝔤)) :
      0 ≤ ξ (coordinateConjugationField I e ((𝔟) i) p) ^ order := by
    rw [pow_mul]
    exact sq_nonneg _
  have hpos : 0 < ((harishChandraCoordinateOperator (d := d) I e hG).principalSymbol p ξ).re +
      ∑ i, ξ (coordinateConjugationField I e ((𝔟) i) p) ^ order := by
    by_cases hconj : IsCoordinateConormalToConjugation I e p ξ
    · exact add_pos_of_pos_of_nonneg
        (harishChandraCoordinateOperator_principalSymbol_re_pos I e he hs hG μ hp.1 hp.2 ξ hξ hconj)
        (Finset.sum_nonneg fun i _ ↦ hnonneg i)
    · obtain ⟨i, hi⟩ := exists_coordinateConjugationField_finBasis_ne_zero I e p ξ hconj
      apply add_pos_of_nonneg_of_pos
        (harishChandraCoordinateOperator_principalSymbol_re_nonneg I e hG p ξ)
      apply Finset.sum_pos' (fun j _ ↦ hnonneg j)
      refine ⟨i, Finset.mem_univ i, ?_⟩
      rw [pow_mul]
      exact sq_pos_of_ne_zero (pow_ne_zero _ hi)
  rw [harishChandraEllipticCoordinateOperator_principalSymbol] at hzero
  have hre := congrArg Complex.re hzero
  simp only [Complex.add_re, ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re,
    Complex.zero_re] at hre
  exact hpos.ne' hre

end Langlands.Archimedean
