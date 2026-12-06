import Langlands.Shimura.Unitary.SignatureSimilitudeDeformation

/-! Projectors onto spectral clusters whose roots are separated from the complement. -/

noncomputable section

open Matrix Set
open scoped BigOperators Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Eigenvalues" => Fin n → ℂ

private def clusterDenominator (S : Finset (Fin n)) (d : Eigenvalues) (j : Fin n) : ℂ :=
  ∏ k ∈ S, (d j - d k)

/-- A polynomial matrix expression projecting onto the chosen cluster on the diagonal.
Only differences between the cluster and its complement occur in denominators. -/
def spectralClusterProjection (S : Finset (Fin n)) (d : Eigenvalues) (X : Mat) : Mat :=
  (Sᶜ.toList.map fun j => 1 - (clusterDenominator S d j)⁻¹ • indexProduct X S d).prod

private theorem clusterDenominator_ne_zero (S : Finset (Fin n)) (d : Eigenvalues)
    (hd : ∀ i ∈ S, ∀ j ∉ S, d i ≠ d j) (j : Fin n) (hj : j ∉ S) :
    clusterDenominator S d j ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (hd i hi j hj).symm

/-- Separation from the complement suffices for the diagonal formula, even when
values repeat within the cluster or within its complement. -/
def SignatureSpectralClusterStatement (S : Finset (Fin n)) (d : Eigenvalues) : Prop :=
  (∀ i ∈ S, ∀ j ∉ S, d i ≠ d j) →
    spectralClusterProjection S d (diagonal d) = diagonal (fun i => if i ∈ S then 1 else 0)

theorem signatureSpectralCluster (S : Finset (Fin n)) (d : Eigenvalues) :
    SignatureSpectralClusterStatement S d := by
  intro hd
  let w (j i : Fin n) : ℂ := 1 - (clusterDenominator S d j)⁻¹ * clusterDenominator S d i
  have hw (j : Fin n) : 1 - (clusterDenominator S d j)⁻¹ • indexProduct (diagonal d) S d =
      diagonal (w j) := by
    rw [indexProduct_diagonal, ← diagonal_smul, ← diagonal_one, ← diagonal_sub]
    rfl
  have hdiag (l : List (Fin n)) : (l.map fun j => diagonal (w j)).prod =
      diagonal (fun i => (l.map fun j => w j i).prod) := by
    induction l with
    | nil => simp
    | cons j l ih => simp only [List.map_cons, List.prod_cons, ih, diagonal_mul_diagonal]
  unfold spectralClusterProjection
  simp_rw [hw]
  rw [hdiag]
  congr 1
  funext i
  by_cases hi : i ∈ S
  · have hzero : clusterDenominator S d i = 0 := Finset.prod_eq_zero hi (sub_self (d i))
    simp [w, hzero, hi]
  · have hmem : (0 : ℂ) ∈ (Sᶜ.toList.map fun j => w j i) := by
      refine List.mem_map.mpr ⟨i, by simpa using hi, ?_⟩
      simp [w, clusterDenominator_ne_zero S d hd i hi]
    rw [List.prod_eq_zero hmem, ite_eq_right hi]

theorem spectralClusterProjection_conj (S : Finset (Fin n)) (d : Eigenvalues)
    (X : Mat) (U : Matˣ) :
    spectralClusterProjection S d (U.val * X * (U⁻¹ : Matˣ).val) =
      U.val * spectralClusterProjection S d X * (U⁻¹ : Matˣ).val := by
  unfold spectralClusterProjection
  generalize Sᶜ.toList = l
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, indexProduct_conj]
    have he : 1 - (clusterDenominator S d j)⁻¹ • (U.val * indexProduct X S d * (U⁻¹ : Matˣ).val) =
        U.val * (1 - (clusterDenominator S d j)⁻¹ • indexProduct X S d) * (U⁻¹ : Matˣ).val := by
      rw [mul_sub, sub_mul, mul_one, Units.mul_inv, Matrix.mul_smul, Matrix.smul_mul]
    rw [he]
    simp only [mul_assoc, Units.inv_mul_cancel_left]

/-- The projectors depend continuously on the tuple and the matrix on the
cross-cluster separation domain. -/
theorem continuousOn_spectralClusterProjection (S : Finset (Fin n)) :
    ContinuousOn (fun p : Eigenvalues × Mat => spectralClusterProjection S p.1 p.2)
      {p | ∀ i ∈ S, ∀ j ∉ S, p.1 i ≠ p.1 j} := by
  have hp : Continuous (fun p : Eigenvalues × Mat => indexProduct p.2 S p.1) := by
    simp only [indexProduct, linearProduct, List.map_map]
    apply continuous_list_prod
    intro i _
    exact continuous_snd.sub (((continuous_apply i).comp continuous_fst).smul continuous_const)
  unfold spectralClusterProjection
  apply continuousOn_list_prod
  intro j hj
  have hjS : j ∉ S := by simpa using hj
  have hden : Continuous (fun p : Eigenvalues × Mat => clusterDenominator S p.1 j) :=
    continuous_finsetProd _ fun i _ => ((continuous_apply j).comp continuous_fst).sub
      ((continuous_apply i).comp continuous_fst)
  exact continuousOn_const.sub ((hden.continuousOn.inv₀ (fun p hz =>
    clusterDenominator_ne_zero S p.1 hz j hjS)).smul hp.continuousOn)

end Langlands.Shimura
