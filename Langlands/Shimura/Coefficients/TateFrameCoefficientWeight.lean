import Langlands.Shimura.Coefficients.TateFrameWeilPolynomial
import Langlands.Shimura.Coefficients.SimilitudeMultiplierWeight
import Mathlib.RingTheory.Flat.Basic

/-! # Coefficient weight from a Frobenius power in a Tate frame -/

noncomputable section

open AlgebraicGeometry Polynomial Module.End
open Langlands.Cohomology.Weights (hasWeilEigenvalues_of_pow)
open scoped TensorProduct

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.AbelianScheme

variable {A : Type} [Ring A] [Nontrivial A] [Algebra ℚ A] [Module.Finite ℚ A]
  {σ : AlgebraInvolution ℚ A} {L : Type*} [CommRing L] [Algebra ℚ L]
  {K S W : Type} [Field K] [Infinite K] [Algebra ℚ K]
  [CommRing S] [Algebra ℚ S] [Algebra K S] [Algebra S ℂ] [Algebra K ℂ]
  [IsScalarTower ℚ S ℂ] [IsScalarTower K S ℂ]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

set_option maxHeartbeats 1500000 in
/-- The rational Weil polynomial of a positive power of a point gives the
weight of its coefficient action. The polynomial determines the multiplier
weight at the complex point. -/
theorem AlgebraicRepresentation.isWeilNumber_of_pointPolynomial_pow
    (ρ : (σ.baseChange K).AlgebraicRepresentation W) {w : ℤ}
    (hw : ρ.HasRationalScalarWeight w) (φ : L →ₐ[ℚ] S) (a : σ.Points L)
    {q d : ℕ} (hq : 0 < q) (hd : 0 < d) (hP : HasWeilPointPolynomial (q ^ d) (a ^ d))
    (z : ℂ) (hz : HasEigenvalue ((ρ.actVia φ a).toLinearMap.baseChange ℂ) z) :
    Cohomology.Weights.IsWeilNumber q w z := by
  let ψ := (IsScalarTower.toAlgHom ℚ S ℂ).comp φ
  let α : σ.Points L →* Module.End ℂ (ℂ ⊗[K] W) :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (ρ.actVia ψ)
  have hz' : (α a).HasEigenvalue z :=
    (ρ.hasEigenvalue_actVia_baseChange_iff φ a z).mp hz
  refine hasWeilEigenvalues_of_pow (α a) hd.ne' ?_ z hz'
  intro t ht
  rw [← map_pow α] at ht
  let B := ℂ ⊗[K] (K ⊗[ℚ] A)
  let : Nontrivial (K ⊗[ℚ] A) :=
    (Algebra.TensorProduct.includeRight_injective (B := A) (algebraMap ℚ K).injective).nontrivial
  let : Nontrivial B :=
    (Algebra.TensorProduct.includeRight_injective (B := K ⊗[ℚ] A) (algebraMap K ℂ).injective).nontrivial
  let g := σ.towerPoints K ℂ (σ.pointsMap ψ (a ^ d))
  let f : L ⊗[ℚ] A →ₐ[ℚ] B :=
    ((towerMap K ℂ).restrictScalars ℚ).comp (changeCoefficients ψ)
  let μ : B →ₐ[ℂ] Module.End ℂ B := Algebra.lmul ℂ B
  obtain ⟨P, _, hsep, hzero, hroots⟩ := hP
  let PC := P.map (algebraMap ℚ ℂ)
  have hPg : aeval (g.val.1 : B) PC = 0 := by
    rw [← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℚ ℂ B).symm]
    change aeval (f ((a ^ d).val.1 : L ⊗[ℚ] A)) P = 0
    rw [aeval_algHom_apply, hzero, map_zero]
  have hPC (x : ℂ) (hx : eval x PC = 0) : Cohomology.Weights.IsWeilNumber (q ^ d) 1 x :=
    hroots x (by simpa only [PC, eval_map_algebraMap, aeval_def] using hx)
  let T := μ (g.val.1 : B)
  have hPT : aeval T PC = 0 := by rw [show T = μ (g.val.1 : B) from rfl, aeval_algHom_apply, hPg, map_zero]
  have hT (x : ℂ) (hx : T.HasEigenvalue x) : Cohomology.Weights.IsWeilNumber (q ^ d) 1 x := by
    obtain ⟨v, hv⟩ := hx.exists_hasEigenvector
    have he := aeval_apply_of_hasEigenvector (p := PC) hv
    rw [hPT, LinearMap.zero_apply] at he
    exact hPC x ((smul_eq_zero.mp he.symm).resolve_right hv.2)
  have hq' := pow_pos hq d
  have hm := ((σ.baseChange K).baseChange ℂ).isWeilNumber_multiplier_of_aeval g hPg hq' hPC
  exact ρ.isWeilNumber_of_hasEigenvalue_similitude_of_multiplier_weight hw μ
    (Algebra.lmul_injective (R := ℂ)) g hq' hm
    (isSemisimple_of_squarefree_aeval_eq_zero hsep.map.squarefree hPT) hT t ht

set_option maxHeartbeats 1000000 in
/-- A positive power of the framed point can be compared over a finite
residue extension. The identity of cardinalities lets the coefficient
weight descend to the original Frobenius. -/
theorem AlgebraicRepresentation.isWeilNumber_of_tateFrobenius_frame_pow
    (ρ : (σ.baseChange K).AlgebraicRepresentation W) {w : ℤ}
    (hw : ρ.HasRationalScalarWeight w) (φ : L →ₐ[ℚ] S) (a : σ.Points L)
    {k : Type*} [Field k] [Finite k] (X : AbelianScheme (Spec (.of k)))
    (p : ℕ) [Fact p.Prime] {q d m : ℕ} (hq : 0 < q) (hd : 0 < d) (hm : 0 < m)
    (hcard : Nat.card k ^ m = q ^ d)
    (e : L ⊗[ℚ] A ≃ₗ[ℚ] Tate.PrimeAdic.Rational X (Scheme.specAlgebraicClosure k) p)
    (he : TateFrobeniusFrameAgreement X p m (a ^ d) e)
    (z : ℂ) (hz : HasEigenvalue ((ρ.actVia φ a).toLinearMap.baseChange ℂ) z) :
    Cohomology.Weights.IsWeilNumber q w z := by
  apply ρ.isWeilNumber_of_pointPolynomial_pow hw φ a hq hd _ z hz
  rw [← hcard]
  exact hasWeilPointPolynomial_of_rightMultiplication_tateFrobenius X p (a ^ d) hm e he

end Langlands.Shimura.AlgebraInvolution
