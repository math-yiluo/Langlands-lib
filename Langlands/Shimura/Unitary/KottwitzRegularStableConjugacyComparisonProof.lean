import Langlands.Shimura.Unitary.KottwitzRegularChartFromCore
import Langlands.Shimura.Unitary.KottwitzSplitChartPoints
import Langlands.Shimura.Unitary.KottwitzIwasawaDescent
import Langlands.Shimura.Unitary.KottwitzSatakeCartanFixedField
import Langlands.Shimura.Unitary.KottwitzSplitChartCoordinates

/-! # Regular stable conjugacy in a Kottwitz chart -/
noncomputable section

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000

universe u v w uU

open NumberField
open Langlands.BaseChange.Unitary Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.KottwitzUnramified
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Shimura.KottwitzLocal

section Coordinates

variable {E : Type u} {K : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {σ : SecondKindInvolution E K A} {n p l : ℕ} [Fact p.Prime]
  {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}

open KottwitzDual GeometricChart

/-- Conjugate geometric points by solving the equation on one embedding in each CM pair. -/
theorem geometric_conjugator_of_charpoly (C : GeometricChart c θ) (y x : GeometricPoints σ p)
    (hm : y.val.2 = x.val.2)
    (hs : ∀ i, (pointMatrices C (AlgHom.id ℚ _) y i).charpoly.Separable)
    (hc : ∀ i, (pointMatrices C (AlgHom.id ℚ _) y i).charpoly =
      (pointMatrices C (AlgHom.id ℚ _) x i).charpoly) :
    ∃ g : GeometricPoints σ p, g⁻¹ * x * g = y := by
  classical
  let L := PadicAlgCl p
  let e := AlgHom.id ℚ L
  by_cases hn : 0 < n
  · have hq (i : K →+* ℂ) : ∃ q : (Matrix (Fin n) (Fin n) L)ˣ,
        pointMatrices C e y i * q.val = q.val * pointMatrices C e x i :=
      Langlands.TraceFormula.exists_units_conj_of_charpoly_separable (hc i) (hs i)
    choose q hq using hq
    let bar := ComplexEmbedding.conjugate (K := K)
    have hbar (i : K →+* ℂ) : bar (bar i) = i := ComplexEmbedding.involutive_conjugate K i
    have hbar_ne (i : K →+* ℂ) : bar i ≠ i := fun hi =>
      IsTotallyComplex.complexEmbedding_not_isReal i (ComplexEmbedding.isReal_iff.mpr hi)
    let rank := Finite.equivFin (K →+* ℂ)
    let chosen (i : K →+* ℂ) : Prop := rank i < rank (bar i)
    have chosen_bar (i : K →+* ℂ) : chosen (bar i) ↔ ¬ chosen i := by
      change rank (bar i) < rank (bar (bar i)) ↔ ¬ rank i < rank (bar i)
      rw [hbar]
      exact ⟨not_lt_of_gt, fun hi =>
        lt_of_le_of_ne (le_of_not_gt hi) (fun he => hbar_ne i (rank.injective he))⟩
    let U (i : K →+* ℂ) :=
      if chosen i then (q i)⁻¹ else antidiagonalInverseTranspose (q (bar i))⁻¹
    have hU (i : K →+* ℂ) : U (bar i) = antidiagonalInverseTranspose (U i) := by
      by_cases hi : chosen i
      · have hj : ¬ chosen (bar i) := fun hj => (chosen_bar i).mp hj hi
        simp only [U, ite_eq_left hi, ite_eq_right hj, hbar]
      · have hj := (chosen_bar i).mpr hi
        simp only [U, ite_eq_right hi, ite_eq_left hj, antidiagonalInverseTranspose_involutive]
    let eP := AlgHom.id ℚ_[p] L
    have hrestrict : eP.restrictScalars ℚ = e := AlgHom.ext fun _ => rfl
    have hEquiv : IsEquivariantTuple θ (eP.restrictScalars ℚ) (fun i => (U i).val) := by
      intro δ hδ i a b
      have hδid : δ = 1 := AlgEquiv.ext hδ
      rw [hδid, map_one]
      rfl
    have hSim (i : K →+* ℂ) :
        (U i).val * (Matrix.of fun a b => (U (bar i)).val b.rev a.rev) =
          Matrix.diagonal (fun _ => eP (↑(1 : Lˣ) : L)) := by
      have hrev : (Matrix.of fun a b => (U (bar i)).val b.rev a.rev) = (U i)⁻¹.val := by
        ext a b
        rw [Matrix.of_apply, hU, antidiagonalInverseTranspose_apply, Fin.rev_rev, Fin.rev_rev]
      rw [hrev, Units.val_one, map_one, Matrix.diagonal_one]
      exact (U i).val_inv
    obtain ⟨g, hg, _⟩ := C.exists_pointMatrices_of_equivariant eP hn hEquiv 1 hSim
    rw [hrestrict] at hg
    have hgU (i : K →+* ℂ) : pointMatrixUnit C e i g = U i := by
      apply Units.ext
      exact congrFun hg i
    let z := g⁻¹ * x * g
    have hz (i : K →+* ℂ) (hi : chosen i) : pointMatrices C e z i = pointMatrices C e y i := by
      have hui : U i = (q i)⁻¹ := ite_eq_left hi
      have hginv : pointMatrices C e g⁻¹ i = (q i).val := by
        rw [← pointMatrixUnit_val, map_inv, hgU, hui, inv_inv]
      unfold z
      rw [pointMatrices_mul, pointMatrices_mul, hginv, ← pointMatrixUnit_val C e i g, hgU, hui,
        ← hq, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    have hmz : AlgebraInvolution.Points.multiplier σ.rationalInvolution L z =
        AlgebraInvolution.Points.multiplier σ.rationalInvolution L y := by
      change g.val.2⁻¹ * x.val.2 * g.val.2 = y.val.2
      rw [hm, mul_comm _ x.val.2, mul_assoc, inv_mul_cancel, mul_one]
    refine ⟨g, pointMatrices_injective C e hn ?_⟩
    change pointMatrices C e z = _
    funext i
    by_cases hi : chosen i
    · exact hz i hi
    have hu : pointMatrixUnit C e (bar i) z = pointMatrixUnit C e (bar i) y :=
      Units.ext (hz (bar i) ((chosen_bar i).mpr hi))
    have hinv : pointMatrices C e z⁻¹ (bar i) = pointMatrices C e y⁻¹ (bar i) := by
      rw [← pointMatrixUnit_val, ← pointMatrixUnit_val, map_inv, map_inv, hu]
    ext a b
    rw [pointMatrices_eq_multiplier_mul C e hn z, pointMatrices_eq_multiplier_mul C e hn y,
      hmz, hinv]
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    refine ⟨1, ?_⟩
    rw [inv_one, one_mul, mul_one]
    apply Subtype.ext
    refine Prod.ext (Units.ext ?_) hm.symm
    apply C.coordinates.injective
    funext i a
    exact Fin.elim0 a

/-- The multiplier and the local characteristic polynomials classify the regular stable class. -/
theorem kottwitzRegularStableConjugacyComparison
    (X : UnramifiedExtensionDatum.{u, v, w, uU} c θ l)
    (γ x : LocalPoints σ (rationalPrimePlace p)) : KottwitzRegularStableConjugacyComparison X γ x := by
  intro hγ
  constructor
  · exact fun h => ⟨Units.ext (multiplier_eq_of_isStablyConjugate h).symm,
      fun q => (charpoly_chart_of_isStablyConjugate X.geometric h q).symm⟩
  rintro ⟨hm,hc⟩
  refine geometric_conjugator_of_charpoly X.geometric _ _ ?_ hγ ?_
  · exact congrArg (Units.map (baseEmbedding p).toRingHom.toMonoidHom) hm
  intro i
  rw [pointMatrices_baseGeometricPoints, pointMatrices_baseGeometricPoints,
    Matrix.charpoly_map, Matrix.charpoly_map]
  exact congrArg (Polynomial.map (X.geometric.placeEmbedding i)) (hc (harrisPlace p θ i))

end Coordinates
end Langlands.Shimura.KottwitzLocal
