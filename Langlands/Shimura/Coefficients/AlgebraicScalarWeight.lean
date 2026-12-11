import Langlands.Shimura.Coefficients.AlgebraicCurveCoefficients
import Langlands.Shimura.Unitary.SimilitudeScalarSplitCentre

/-! # Scalar weights after extending the coefficient field -/

noncomputable section

open scoped TensorProduct LaurentPolynomial

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Shimura.AlgebraicCurve

variable {K A W : Type} [Field K] [Ring A] [Algebra K A]
  [AddCommGroup W] [Module K W] {σ : AlgebraInvolution K A}

private theorem diagonalPoints_scalarSimilitude {S : Type} [CommRing S] [Algebra K S]
    (t : Kˣ) :
    σ.diagonalPoints S (σ.scalarSimilitude t) =
      (σ.baseChange S).scalarSimilitude (Units.map (algebraMap K S).toMonoidHom t) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change (Algebra.TensorProduct.includeRight : A →ₐ[K] S ⊗[K] A)
      (algebraMap K A t) = algebraMap S (S ⊗[K] A) (algebraMap K S t)
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K S]
  · exact map_pow (Units.map (algebraMap K S).toMonoidHom) t 2

private theorem pointsMap_laurentScalar {S : Type} [CommRing S] [Algebra K S] (t : Sˣ) :
    σ.pointsMap ((laurentEval t : LaurentPolynomial K →ₐ[K] S))
        ((σ.baseChange (LaurentPolynomial K)).scalarSimilitude (LaurentPolynomial.isUnit_T 1).unit) =
      (σ.baseChange S).scalarSimilitude t := by
  rw [pointsMap_scalarSimilitude]
  congr 1
  apply Units.ext
  change laurentEval t ((LaurentPolynomial.isUnit_T (R := K) 1).unit : LaurentPolynomial K) =
    (t : S)
  rw [IsUnit.unit_spec, laurentEval_T, zpow_one]

/-- The central scalar similitudes over the ground field act through the
integer power character of weight `w`. -/
def AlgebraicRepresentation.HasRationalScalarWeight
    (ρ : σ.AlgebraicRepresentation W) (w : ℤ) : Prop :=
  ∀ (t : Kˣ) (x : W), ρ.rationalAction (σ.scalarSimilitude t) x = (t : K) ^ w • x

/-- A central scalar weight specified on the rational points over an infinite
field acts by the same power character over every coefficient algebra. -/
theorem AlgebraicRepresentation.act_scalarSimilitude_of_rationalAction [Infinite K]
    (ρ : σ.AlgebraicRepresentation W) (w : ℤ)
    (hw : ρ.HasRationalScalarWeight w)
    {S : Type} [CommRing S] [Algebra K S] (t : Sˣ) (x : S ⊗[K] W) :
    ρ.act S ((σ.baseChange S).scalarSimilitude t) x = (t ^ w : Sˣ).val • x := by
  let b := Module.Free.chooseBasis K W
  have h (y : W) : ρ.act S ((σ.baseChange S).scalarSimilitude t) ((1 : S) ⊗ₜ[K] y) =
      (t ^ w : Sˣ).val • ((1 : S) ⊗ₜ[K] y) := by
    apply (b.baseChange S).repr.injective
    ext i
    let c := (b.coord i).comp (TensorProduct.lid K W).toLinearMap
    have hc {U : Type} [CommRing U] [Algebra K U] (z : U ⊗[K] W) :
        coefficient c z = (b.baseChange U).repr z i := by
      induction z using TensorProduct.inductionOn with
      | tmul a v => simp [c, Module.Basis.coord_apply, Algebra.smul_def, mul_comm]
      | add a v ha hv => simp [ha, hv]
    let L := LaurentPolynomial K
    let g : σ.Points L :=
      (σ.baseChange L).scalarSimilitude (LaurentPolynomial.isUnit_T 1).unit
    let p : L := coefficient c (ρ.act L g ((1 : L) ⊗ₜ[K] y))
    have heval {U : Type} [CommRing U] [Algebra K U] (u : Uˣ) :
        laurentEval u p =
          coefficient c (ρ.act U ((σ.baseChange U).scalarSimilitude u) ((1 : U) ⊗ₜ[K] y)) := by
      have he := (coefficient_act_map ρ (laurentEval u) g ((1 : K) ⊗ₜ[K] y) c).symm
      have hg : σ.pointsMap ((laurentEval u : L →ₐ[K] U).restrictScalars K) g =
          (σ.baseChange U).scalarSimilitude u := pointsMap_laurentScalar u
      rw [hg] at he
      simpa only [constantVector, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        _root_.map_one] using he
    have hp : p = LaurentPolynomial.C (b.repr y i) * LaurentPolynomial.T w := by
      apply laurentEval_ext
      intro u
      have hd : σ.diagonalPoints K (σ.scalarSimilitude u) = (σ.baseChange K).scalarSimilitude u := by
        simpa [Algebra.algebraMap_self] using diagonalPoints_scalarSimilitude (σ := σ) (S := K) u
      rw [heval, hc, ← hd, ρ.act_diagonalPoints, LinearEquiv.baseChange_tmul, hw u y]
      rw [Module.Basis.baseChange_repr_tmul, smul_eq_mul, mul_one,
        map_smul, Finsupp.smul_apply, smul_eq_mul]
      change (u : K) ^ w * b.repr y i =
        LaurentPolynomial.eval₂ (algebraMap K K) u (LaurentPolynomial.C (b.repr y i) *
          LaurentPolynomial.T w)
      rw [LaurentPolynomial.eval₂_C_mul_T, Algebra.algebraMap_self_apply,
        Units.val_zpow_eq_zpow_val, mul_comm]
    rw [← hc, ← heval, hp, _root_.map_mul, laurentEval_T]
    simp [laurentEval, Algebra.smul_def, mul_comm]
  induction x using TensorProduct.inductionOn with
  | tmul s y =>
    have hs : s ⊗ₜ[K] y = s • ((1 : S) ⊗ₜ[K] y) := by simp [TensorProduct.smul_tmul']
    rw [hs, LinearEquiv.map_smul, h, smul_comm]
  | add y z hy hz => simp only [map_add, smul_add, hy, hz]

end Langlands.Shimura.AlgebraInvolution
