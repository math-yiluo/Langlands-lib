import Langlands.Shimura.PEL.HarrisKottwitzSimilitudeField
import Langlands.Algebra.DivisionFieldEmbeddingsProof
import Langlands.Shimura.Unitary.Adelic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Minpoly.Basic

/-! # Rational transporters between geometrically conjugate similitudes -/

noncomputable section

open Polynomial NumberField
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura

namespace AlgebraInvolution

variable {A : Type*} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

/-- Two rational similitudes are geometrically conjugate when their images in the
similitude group over an algebraic closure of `ℚ` are conjugate. -/
def IsGeometricallyConjugate (γ γ' : σ.similitudes) : Prop :=
  IsConj (σ.diagonalPoints (AlgebraicClosure ℚ) γ) (σ.diagonalPoints (AlgebraicClosure ℚ) γ')

variable {σ}

/-- The product `σ(d) d` is fixed by the involution. -/
theorem units_units_mul_self (d : Aˣ) : σ.units (σ.units d * d) = σ.units d * d := by
  rw [units_mul, units_units]

/-- Rational similitudes whose images over a field are conjugate have the same
multiplier. -/
theorem multiplier_eq_of_isConj_diagonalPoints (K : Type*) [Field K] [Algebra ℚ K]
    {γ γ' : σ.similitudes} (h : IsConj (σ.diagonalPoints K γ) (σ.diagonalPoints K γ')) :
    σ.multiplier γ = σ.multiplier γ' := by
  have hm := (Points.multiplier σ K).map_isConj h
  rw [isConj_iff_eq, diagonalPoints_multiplier, diagonalPoints_multiplier] at hm
  exact Units.map_injective (f := (algebraMap ℚ K).toMonoidHom) (algebraMap ℚ K).injective hm

end AlgebraInvolution

/-- If a ring homomorphism sends the scalars of `F` to central elements and the image
of `a'` is the conjugate of the image of `a` by a unit, then the same holds for every
polynomial expression over `F` in `a` and `a'`. -/
theorem ringHom_aeval_eq_conj {F A B : Type*} [CommRing F] [Ring A] [Algebra F A] [Ring B]
    (ι : A →+* B) (hc : ∀ (f : F) (b : B), Commute (ι (algebraMap F A f)) b)
    {a a' : A} (x : Bˣ) (h : ι a' = x * ι a * ↑x⁻¹) (p : F[X]) :
    ι (aeval a' p) = x * ι (aeval a p) * ↑x⁻¹ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, add_mul]
  | monomial k f =>
    simp only [aeval_monomial, map_mul, map_pow, h, Units.conj_pow]
    rw [← mul_assoc, ← mul_assoc, (hc f x).eq]
    simp only [mul_assoc]

/-- Under the hypotheses of `ringHom_aeval_eq_conj`, an injective homomorphism shows
that `a'` is a root of the minimal polynomial of `a` over `F`. -/
theorem aeval_minpoly_eq_zero_of_ringHom_conj {F A B : Type*} [CommRing F] [Ring A]
    [Algebra F A] [Ring B] (ι : A →+* B) (hι : Function.Injective ι)
    (hc : ∀ (f : F) (b : B), Commute (ι (algebraMap F A f)) b)
    {a a' : A} (x : Bˣ) (h : ι a' = x * ι a * ↑x⁻¹) :
    aeval a' (minpoly F a) = 0 := by
  apply hι
  rw [ringHom_aeval_eq_conj ι hc x h, minpoly.aeval, map_zero, mul_zero, zero_mul]

/-- After scalar extension of a ring `A` with central `F`-scalars, the images of the
`F`-scalars remain central. -/
theorem commute_includeRight_algebraMap {F A K : Type*} [CommRing F] [Ring A] [Algebra F A]
    [Algebra ℚ A] [CommRing K] [Algebra ℚ K] (f : F) (b : K ⊗[ℚ] A) :
    Commute (Algebra.TensorProduct.includeRight (R := ℚ) (A := K) (algebraMap F A f)) b := by
  induction b using TensorProduct.inductionOn with
  | tmul k a =>
    change ((1 : K) ⊗ₜ[ℚ] algebraMap F A f) * (k ⊗ₜ[ℚ] a) =
      (k ⊗ₜ[ℚ] a) * ((1 : K) ⊗ₜ[ℚ] algebraMap F A f)
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one, Algebra.commutes]
  | add x y hx hy => exact hx.add_right hy

namespace CentralSimpleUnitaryData

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "σ" => D.rationalInvolution

/-- If the images of two rational similitudes over a field `K` are conjugate, then the
underlying element of the second is a root of the minimal polynomial over the CM centre
of the underlying element of the first. -/
theorem aeval_minpoly_eq_zero_of_isConj_diagonalPoints (K : Type) [Field K] [Algebra ℚ K]
    {γ γ' : (σ).similitudes}
    (h : IsConj ((σ).diagonalPoints K γ) ((σ).diagonalPoints K γ')) :
    aeval ((σ).underlyingUnit γ' : A) (minpoly F ((σ).underlyingUnit γ : A)) = 0 := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  have h1 := congrArg (fun z : (σ).Points K => ((z.1.1 : (K ⊗[ℚ] A)ˣ) : K ⊗[ℚ] A)) hc
  refine aeval_minpoly_eq_zero_of_ringHom_conj
    (Algebra.TensorProduct.includeRight (R := ℚ) (A := K) (B := A)).toRingHom
    (Algebra.TensorProduct.includeRight_injective (algebraMap ℚ K).injective)
    (fun f b => commute_includeRight_algebraMap f b) c.1.1 ?_
  exact h1.symm

/-- **Rational transporter.** In the division case, let `γ` and `γ'` be rational
similitudes with the same multiplier such that the underlying element of `γ'` is a
root of the minimal polynomial over the CM centre of the underlying element of `γ`.
Then some unit `d` of the algebra conjugates `γ` to `γ'`, and `σ(d) d` commutes with
`γ`. -/
theorem exists_conj_commute_of_aeval_minpoly_eq_zero (hD : D.IsDivision)
    {γ γ' : (σ).similitudes} (hm : (σ).multiplier γ = (σ).multiplier γ')
    (hp : aeval ((σ).underlyingUnit γ' : A) (minpoly F ((σ).underlyingUnit γ : A)) = 0) :
    ∃ d : Aˣ, (σ).underlyingUnit γ' = d * (σ).underlyingUnit γ * d⁻¹ ∧
      Commute ((σ).units d * d) ((σ).underlyingUnit γ) := by
  classical
  let := D.divisionRingOfIsDivision hD
  let := D.finite
  let := D.central
  set g : Aˣ := (σ).underlyingUnit γ with hg_def
  set g' : Aˣ := (σ).underlyingUnit γ' with hg'_def
  have hint : IsIntegral F (g : A) := Algebra.IsIntegral.isIntegral _
  have hirr : Irreducible (minpoly F (g : A)) := minpoly.irreducible hint
  set p := minpoly F (g : A) with hp_def
  let : Fact (Irreducible p) := ⟨hirr⟩
  let : FiniteDimensional F (AdjoinRoot p) := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have hvan (x : A) (hx : aeval x p = 0) (q : F[X]) (hq : q ∈ Ideal.span {p}) :
      aeval x q = 0 := by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hq
    rw [map_mul, hx, mul_zero]
  let lift (x : A) (hx : aeval x p = 0) : AdjoinRoot p →ₐ[F] A :=
    Ideal.Quotient.liftₐ (Ideal.span {p}) (aeval x) (hvan x hx)
  have hlift (x : A) (hx : aeval x p = 0) : lift x hx (AdjoinRoot.root p) = x :=
    aeval_X x
  have hpg : aeval (g : A) p = 0 := minpoly.aeval F (g : A)
  obtain ⟨u, hu⟩ := Langlands.CentralDivision.fieldEmbeddingsConjugate F A (AdjoinRoot p)
    (lift (g : A) hpg) (lift (g' : A) hp)
  have h0 := hu (AdjoinRoot.root p)
  rw [hlift (g : A) hpg, hlift (g' : A) hp] at h0
  have hconj : g' = u⁻¹ * g * u := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, h0]
    simp only [← mul_assoc, Units.inv_mul, one_mul]
    rw [mul_assoc, Units.inv_mul, mul_one]
  refine ⟨u⁻¹, by rw [hconj, inv_inv], ?_⟩
  set d : Aˣ := u⁻¹
  have hgg : g' = d * g * d⁻¹ := by rw [hconj, inv_inv]
  set s : Aˣ := AlgebraInvolution.scalarUnits ((σ).multiplier γ) with hs_def
  have hs : g * (σ).units g = s :=
    ((σ).mem_similitudes_iff_units γ.1).mp γ.2
  have hs' : g' * (σ).units g' = s := by
    rw [hs_def, hm]
    exact ((σ).mem_similitudes_iff_units γ'.1).mp γ'.2
  have e1 : (σ).units g = g⁻¹ * s := eq_inv_mul_of_mul_eq hs
  have e2 : (σ).units g' = g'⁻¹ * s := eq_inv_mul_of_mul_eq hs'
  rw [hgg, AlgebraInvolution.units_mul, AlgebraInvolution.units_mul,
    AlgebraInvolution.units_inv, e1] at e2
  have hsc : s * (σ).units d = (σ).units d * s :=
    (AlgebraInvolution.scalarUnits_commute _ _).eq
  have e3 : ((σ).units d)⁻¹ * g⁻¹ * (σ).units d * s = d * g⁻¹ * d⁻¹ * s := by
    calc ((σ).units d)⁻¹ * g⁻¹ * (σ).units d * s
        = ((σ).units d)⁻¹ * (g⁻¹ * (s * (σ).units d)) := by
          rw [hsc]; group
      _ = (d * g * d⁻¹)⁻¹ * s := by rw [← e2]; group
      _ = d * g⁻¹ * d⁻¹ * s := by group
  have e4 := mul_right_cancel e3
  have hinv : Commute ((σ).units d * d) g⁻¹ := by
    change (σ).units d * d * g⁻¹ = g⁻¹ * ((σ).units d * d)
    calc (σ).units d * d * g⁻¹ = (σ).units d * (d * g⁻¹ * d⁻¹) * d := by group
      _ = (σ).units d * (((σ).units d)⁻¹ * g⁻¹ * (σ).units d) * d := by rw [e4]
      _ = g⁻¹ * ((σ).units d * d) := by group
  simpa using hinv.inv_right

/-- **Rational transporter for geometrically conjugate similitudes.** In the division
case, if two rational similitudes are conjugate over a field `K`, then some unit `d` of
the algebra conjugates the first to the second, and `σ(d) d` commutes with the first. -/
theorem exists_conj_commute_of_isConj_diagonalPoints (hD : D.IsDivision) (K : Type)
    [Field K] [Algebra ℚ K] {γ γ' : (σ).similitudes}
    (h : IsConj ((σ).diagonalPoints K γ) ((σ).diagonalPoints K γ')) :
    ∃ d : Aˣ, (σ).underlyingUnit γ' = d * (σ).underlyingUnit γ * d⁻¹ ∧
      Commute ((σ).units d * d) ((σ).underlyingUnit γ) :=
  D.exists_conj_commute_of_aeval_minpoly_eq_zero hD
    (AlgebraInvolution.multiplier_eq_of_isConj_diagonalPoints K h)
    (D.aeval_minpoly_eq_zero_of_isConj_diagonalPoints K h)

/-- The case of an algebraic closure of `ℚ`. -/
theorem exists_conj_commute_of_isGeometricallyConjugate (hD : D.IsDivision)
    {γ γ' : (σ).similitudes} (h : (σ).IsGeometricallyConjugate γ γ') :
    ∃ d : Aˣ, (σ).underlyingUnit γ' = d * (σ).underlyingUnit γ * d⁻¹ ∧
      Commute ((σ).units d * d) ((σ).underlyingUnit γ) :=
  D.exists_conj_commute_of_isConj_diagonalPoints hD (AlgebraicClosure ℚ) h

end CentralSimpleUnitaryData

end Langlands.Shimura
