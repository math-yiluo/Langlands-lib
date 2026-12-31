import Langlands.Stabilization.Local.WeightedPadic.LaurentLimit
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Separated fractions for finite-dimensional operators -/

noncomputable section
open Classical Filter
open scoped Topology

namespace Langlands.Stabilization.Local.WeightedPadic.FaceLaurent
open Spectral WeightedReal

universe v r

variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {Y : Type r} [Zero Y] [TopologicalSpace Y] {S : Set (RealTorus Λ)}

section Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : RealTorus Λ → Y → Matrix ι ι ℂ}

theorem det (hA : ∀ i j, Fraction S (fun s y => A s y i j)) :
    Fraction S (fun s y => (A s y).det) := by
  simp only [Matrix.det_apply']
  refine Fraction.sum Finset.univ (fun (σ : Equiv.Perm ι) s y =>
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A s y (σ i) i) ?_
  intro σ _
  exact (Fraction.const _).mul (Fraction.prod _ (fun i s y => A s y (σ i) i)
    fun i _ => hA _ _)

theorem invMatrix (hA : ∀ i j, Fraction S (fun s y => A s y i j))
    (hc : ∀ s ∈ S, ContinuousAt (A s) 0) (hu : ∀ s ∈ S, IsUnit (A s 0)) (i j : ι) :
    Fraction S (fun s y => (A s y)⁻¹ i j) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((det hA).inv ?_ ?_).mul (det (A := fun s y =>
    (A s y).updateRow j (Pi.single i 1)) ?_)
  · exact fun s hs => continuous_id.matrix_det.continuousAt.comp (hc s hs)
  · exact fun s hs => (Matrix.isUnit_iff_isUnit_det _ |>.mp (hu s hs)).ne_zero
  · intro k l
    by_cases he : k = j
    · simp only [Matrix.updateRow_apply, he, ↓reduceIte]
      exact Fraction.const _
    · simp only [Matrix.updateRow_apply, he, ↓reduceIte]
      exact hA k l
end Matrix

section Operators
variable {H K G : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]

/-- Matrix coordinates for the fixed spaces. -/
def coords : (H →L[ℂ] K) ≃ₗ[ℂ]
    Matrix (Fin (Module.finrank ℂ K)) (Fin (Module.finrank ℂ H)) ℂ :=
  LinearMap.toContinuousLinearMap.symm.trans
    (LinearMap.toMatrix (Module.finBasis ℂ H) (Module.finBasis ℂ K))

private def endCoords : (H →L[ℂ] H) ≃+*
    Matrix (Fin (Module.finrank ℂ H)) (Fin (Module.finrank ℂ H)) ℂ where
  toAddEquiv := coords.toAddEquiv
  map_mul' := fun A B => LinearMap.toMatrix_mul (Module.finBasis ℂ H) A.toLinearMap B.toLinearMap

def Operator (S : Set (RealTorus Λ)) (A : RealTorus Λ → Y → H →L[ℂ] K) : Prop :=
  ∀ i j, Fraction S (fun s y => coords (A s y) i j)

namespace Operator

variable {A : RealTorus Λ → Y → H →L[ℂ] K} {B : RealTorus Λ → Y → K →L[ℂ] G}

theorem comp (hB : Operator S B) (hA : Operator S A) :
    Operator S (fun s y => (B s y).comp (A s y)) := by
  intro i j
  have hc (s y) : coords ((B s y).comp (A s y)) = coords (B s y) * coords (A s y) :=
    LinearMap.toMatrix_comp (Module.finBasis ℂ H) (Module.finBasis ℂ K) (Module.finBasis ℂ G)
      (B s y).toLinearMap (A s y).toLinearMap
  simp only [hc, Matrix.mul_apply]
  exact Fraction.sum _ (fun k s y => coords (B s y) i k * coords (A s y) k j)
    fun k _ => (hB i k).mul (hA k j)

theorem ringInverse {W : RealTorus Λ → Y → H →L[ℂ] H} (hW : Operator S W)
    (hc : ∀ s ∈ S, ContinuousAt (W s) 0) (hu : ∀ s ∈ S, IsUnit (W s 0)) :
    Operator S (fun s y => Ring.inverse (W s y)) := by
  intro i j
  have he (s y) : coords (Ring.inverse (W s y)) = (coords (W s y))⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact map_ringInverse endCoords (W s y)
  simp only [he]
  have hcc : Continuous (fun W : H →L[ℂ] H => coords W) :=
    (coords (H := H) (K := H)).toLinearMap.continuous_of_finiteDimensional
  exact invMatrix (A := fun s y => coords (W s y)) hW
    (fun s hs => hcc.continuousAt.comp (hc s hs))
    (fun s hs => (hu s hs).map endCoords) i j

theorem polynomial (D : Finset Λ) (T : Λ → H →L[ℂ] K) :
    Operator (Y := Y) S (fun s _ => ∑ x ∈ D, phase x s • T x) := by
  intro i j
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Fraction.sum _ (fun x s _ => phase x s * coords (T x) i j) fun x _ =>
    (Fraction.phase_term x).mul (Fraction.const _)

theorem imaginary (J : IntertwinerFraction Λ H K) (φ : Y → RealTorus Λ)
    (hφ : ContinuousAt φ 0) (h0 : φ 0 = 0) (hr : S ⊆ J.regular) :
    Operator S (fun s y => J.imaginary (s + φ y)) := by
  have hp (x : Λ) : Fraction S (fun s y => phase x (s + φ y)) := by
    simp only [phase_add]
    exact (Separated.term x _).fraction
  let d := fun s y => laurent J.den (fun x => phase x (s + φ y))
  have hd : Fraction S d := Fraction.sum J.den.support (fun x s y =>
    phase x (s + φ y) * J.den x) (fun x _ => (hp x).mul (Fraction.const _))
  have hd' : Continuous (fun z : RealTorus Λ => laurent J.den (fun x => phase x z)) :=
    continuous_finsetSum _ fun x _ => (phase_continuous x).smul continuous_const
  have hc (s) : ContinuousAt (d s) 0 :=
    hd'.continuousAt.comp (continuousAt_const.add hφ)
  have hz (s) (hs : s ∈ S) : d s 0 ≠ 0 := by
    simp only [d, h0, add_zero]
    exact (hr hs).1
  intro i j
  simp only [IntertwinerFraction.imaginary, IntertwinerFraction.value, laurent, Finsupp.sum,
    map_smul, map_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  exact (hd.inv (fun s _ => hc s) hz).mul (Fraction.sum J.num.support (fun x s y =>
    phase x (s + φ y) * coords (J.num x) i j) (fun x _ => (hp x).mul (Fraction.const _)))

theorem trace {W : RealTorus Λ → Y → H →L[ℂ] H} (hW : Operator S W) :
    Fraction S (fun s y => LinearMap.trace ℂ H (W s y).toLinearMap) := by
  simp only [LinearMap.trace_eq_matrix_trace ℂ (Module.finBasis ℂ H), Matrix.trace,
    Matrix.diag_apply]
  exact Fraction.sum _ (fun i s y => coords (W s y) i i) fun i _ => hW i i

end Operator
end Operators
end Langlands.Stabilization.Local.WeightedPadic.FaceLaurent
