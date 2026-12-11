import Langlands.Shimura.Coefficients.AlgebraicPointScalarExtension
import Langlands.Shimura.Coefficients.SimilitudeFrobeniusWeight

/-! # Weil weights from a rational polynomial of a similitude -/

noncomputable section

open scoped TensorProduct
open Polynomial Module.End Langlands.Cohomology.Weights

namespace Langlands.Shimura.AlgebraInvolution

variable {A : Type} [Ring A] [Algebra ℚ A] {σ : AlgebraInvolution ℚ A}
  {L : Type*} [CommRing L] [Algebra ℚ L]

/-- The underlying algebra element of a similitude has a monic separable
rational annihilator with complex roots of Weil weight one. -/
def HasWeilPointPolynomial (q : ℕ) (a : σ.Points L) : Prop :=
  ∃ P : ℚ[X], P.Monic ∧ P.Separable ∧ aeval (a.val.1 : L ⊗[ℚ] A) P = 0 ∧
    ∀ z : ℂ, aeval z P = 0 → IsWeilNumber q 1 z

variable [Module.Finite ℚ A]
  {K S W : Type} [Field K] [Infinite K] [Algebra ℚ K]
  [CommRing S] [Algebra ℚ S] [Algebra K S] [Algebra S ℂ] [Algebra K ℂ]
  [IsScalarTower ℚ S ℂ] [IsScalarTower K S ℂ]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

set_option maxHeartbeats 1300000 in
/-- A polynomial of a positive power, with that power's multiplier, gives
Weil eigenvalues for the action of the original point in any algebraic
representation with the specified scalar character. -/
theorem AlgebraicRepresentation.isWeilNumber_of_hasWeilPointPolynomial_pow
    (ρ : (σ.baseChange K).AlgebraicRepresentation W) {w : ℤ}
    (hw : ρ.HasRationalScalarWeight w) (φ : L →ₐ[ℚ] S) (a : σ.Points L)
    {q d : ℕ} (hq : 0 < q) (hd : 0 < d)
    (hm : (Points.multiplier σ L (a ^ d) : L) = (q ^ d : ℕ))
    (hP : HasWeilPointPolynomial (q ^ d) (a ^ d))
    (z : ℂ) (hz : HasEigenvalue ((ρ.actVia φ a).toLinearMap.baseChange ℂ) z) :
    IsWeilNumber q w z := by
  let ψ := (IsScalarTower.toAlgHom ℚ S ℂ).comp φ
  let α : σ.Points L →* Module.End ℂ (ℂ ⊗[K] W) :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (ρ.actVia ψ)
  have hz' : (α a).HasEigenvalue z :=
    (ρ.hasEigenvalue_actVia_baseChange_iff φ a z).mp hz
  refine hasWeilEigenvalues_of_pow (α a) hd.ne' ?_ z hz'
  intro y hy
  rw [← map_pow α] at hy
  let B := ℂ ⊗[K] (K ⊗[ℚ] A)
  let g := σ.towerPoints K ℂ (σ.pointsMap ψ (a ^ d))
  let f : L ⊗[ℚ] A →ₐ[ℚ] B :=
    ((towerMap K ℂ).restrictScalars ℚ).comp (changeCoefficients ψ)
  let μ : B →ₐ[ℂ] Module.End ℂ B := Algebra.lmul ℂ B
  obtain ⟨P, _, hsep, hzero, hroots⟩ := hP
  have hPg : aeval (g.val.1 : B) P = 0 := by
    change aeval (f ((a ^ d).val.1 : L ⊗[ℚ] A)) P = 0
    rw [aeval_algHom_apply, hzero, map_zero]
  let F := μ (g.val.1 : B)
  have hFP : aeval F (P.map (algebraMap ℚ ℂ)) = 0 := by
    rw [← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℚ ℂ _).symm]
    change aeval ((μ.restrictScalars ℚ) (g.val.1 : B)) P = 0
    rw [aeval_algHom_apply, hPg, map_zero]
  have hFg (x : ℂ) (hx : F.HasEigenvalue x) : IsWeilNumber (q ^ d) 1 x := by
    obtain ⟨v, hv⟩ := hx.exists_hasEigenvector
    have he := aeval_apply_of_hasEigenvector (p := P.map (algebraMap ℚ ℂ)) hv
    rw [hFP, LinearMap.zero_apply, eval_map_algebraMap] at he
    exact hroots x ((smul_eq_zero.mp he.symm).resolve_right hv.2)
  have hg : ((Points.multiplier (σ.baseChange K) ℂ g : ℂˣ) : ℂ) =
      (q ^ d : ℕ) := by
    rw [towerPoints_multiplier, pointsMap_multiplier]
    change ψ (Points.multiplier σ L (a ^ d) : L) = (q ^ d : ℕ)
    rw [hm, map_natCast]
  exact ρ.isWeilNumber_of_hasEigenvalue_similitude hw μ (Algebra.lmul_injective (R := ℂ))
    g (pow_pos hq _) hg
    (isSemisimple_of_squarefree_aeval_eq_zero hsep.map.squarefree hFP) hFg y hy

end Langlands.Shimura.AlgebraInvolution
