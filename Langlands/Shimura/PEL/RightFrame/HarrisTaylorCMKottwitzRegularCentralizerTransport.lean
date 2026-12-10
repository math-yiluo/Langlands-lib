import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularCountTestComparison
import Langlands.Shimura.Unitary.HarrisClozelPlaceFibreCentralizers

/-! # Transport of a regular rational similitude centralizer -/

noncomputable section

open NumberField
open Langlands.BaseChange Langlands.CentralSimple Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.HarrisClozel
open Langlands.Shimura.PEL.KottwitzPointCount
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzGlobal

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] {n : ℕ} {D : CentralSimpleUnitaryData E K A n}

local notation "σ" => D.rationalInvolution
local notation "B" γ:max => (σ).similitudeCentralizerAlgebra γ
local notation "τ" γ:max => (σ).similitudeCentralizerInvolution γ
local notation "g" γ:max => (σ).underlyingUnit γ

private theorem commute_of_regularRational (hD : D.IsDivision) {γ : (σ).similitudes}
    (hγ : IsRegularRational D γ) (x y : A)
    (hx : Commute x (g γ : A)) (hy : Commute y (g γ : A)) : Commute x y := by
  let : DivisionRing A := D.divisionRingOfIsDivision hD
  let := D.finite
  let := D.central
  exact commute_of_commute_regular (F := K) (a := g γ) hγ x y hx hy

/-- In the division case geometric conjugacy identifies the involutive
centralizer algebras of regular rational similitudes. -/
abbrev RegularRationalCentralizerTransportStatement (D : CentralSimpleUnitaryData E K A n) :
    Prop :=
  D.IsDivision →
    ∀ {γ η : D.rationalInvolution.similitudes}, IsRegularRational D γ →
      D.rationalInvolution.IsGeometricallyConjugate γ η →
      Nonempty (RegularCentralizerTransport D γ η)

theorem regularRationalCentralizerTransport :
    RegularRationalCentralizerTransportStatement D := by
  intro hD γ η hγ h
  obtain ⟨d, hd, hc⟩ := D.exists_conj_commute_of_isGeometricallyConjugate hD h
  let m := (σ).centralizerGramUnit γ d hc
  have hm := (σ).centralizerGramUnit_fixed γ d hc
  refine ⟨⟨d, hd, fun b => ?_⟩⟩
  have hcomm : Commute ((τ γ) b) (m : B γ) := by
    change (τ γ) b * (m : B γ) = (m : B γ) * (τ γ) b
    apply Subtype.ext
    exact (commute_of_regularRational hD hγ _ _
      (((σ).mem_similitudeCentralizerAlgebra_iff γ _).mp ((τ γ) b).property).symm
      (((σ).mem_similitudeCentralizerAlgebra_iff γ _).mp (m : B γ).property).symm).eq
  have htwist : (τ γ).hermitianTwist m hm b = (τ γ) b := by
    rw [hermitianTwist_apply, mul_assoc (↑m⁻¹ : B γ), hcomm.eq, ← mul_assoc,
      Units.inv_mul, one_mul]
  have hd' := similitudeCentralizerConj_involution σ γ η d hd hc b
  dsimp only at hd'
  rw [← htwist]
  exact hd'

private theorem conjugations_eq {G : Type*} [Group G] {a b d u x : G}
    (hd : b = d * a * d⁻¹) (hu : b = u * a * u⁻¹)
    (hcomm : ∀ z, Commute z a → Commute z x) :
    d * x * d⁻¹ = u * x * u⁻¹ := by
  have hdiff : Commute (u⁻¹ * d) a := by
    simpa [Commute, SemiconjBy, mul_assoc] using
      congrArg (fun w => u⁻¹ * w * d) (hd.symm.trans hu)
  simpa [mul_assoc] using congrArg (fun w => u * w * d⁻¹) (hcomm _ hdiff).eq

variable {γ η : D.rationalInvolution.similitudes} (e : RegularCentralizerTransport D γ η)
variable (R : Type) [CommRing R] [Algebra ℚ R]

private theorem centralizerInclusion_congr
    (z : R ⊗[ℚ] B γ) :
    (σ).similitudeCentralizerInclusion η R
        (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R)
          ((σ).similitudeCentralizerConj γ η e.conjugator e.conjugates) z) =
      unitConjugationAlgEquiv (F := R) (extendUnit (F := ℚ) R e.conjugator)
        ((σ).similitudeCentralizerInclusion γ R z) := by
  induction z using TensorProduct.inductionOn with
  | tmul r b =>
    change r ⊗ₜ[ℚ] (e.conjugator.val * b.val * (e.conjugator⁻¹ : Aˣ).val) =
      ((1 : R) ⊗ₜ[ℚ] e.conjugator.val) * (r ⊗ₜ[ℚ] b.val) *
        ((1 : R) ⊗ₜ[ℚ] (e.conjugator⁻¹ : Aˣ).val)
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one]
  | add x y hx hy => simp only [map_add, hx, hy]

set_option maxHeartbeats 900000 in
/-- After scalar extension, the point transport induced by a rational
conjugator agrees on the underlying units with any conjugation carrying the
same regular rational entry to the same target. -/
theorem RegularCentralizerTransport.pointsContinuousEquiv_unit_eq_conj
    [TopologicalSpace R] (hD : D.IsDivision) (hγ : IsRegularRational D γ)
    (u : (R ⊗[ℚ] A)ˣ)
    (hu : extendUnit R (g η) = u * extendUnit R (g γ) * u⁻¹)
    (x : (τ γ).Points R) :
    ((σ).baseChange R).underlyingUnit
        ((σ).similitudeCentralizerPointsEquiv η R (e.pointsContinuousEquiv R x)).val =
      u * ((σ).baseChange R).underlyingUnit
        ((σ).similitudeCentralizerPointsEquiv γ R x).val * u⁻¹ := by
  let d := extendUnit (F := ℚ) R e.conjugator
  let C := (σ).similitudeCentralizerPointsEquiv γ R
  let f := ((σ).baseChange R).underlyingUnit
  have hd : extendUnit R (g η) = d * extendUnit R (g γ) * d⁻¹ := by
    simpa only [extendUnit, d, _root_.map_mul, map_inv] using
      congrArg (extendUnit (F := ℚ) R) e.conjugates
  have hx : Commute (f (C x).val) (extendUnit R (g γ)) := by
    have hc : Commute (C x).val ((σ).diagonalPoints R γ) := by
      change (C x).val * (σ).diagonalPoints R γ = (σ).diagonalPoints R γ * (C x).val
      rw [← Subgroup.mem_centralizer_singleton_iff, ← twistedCentralizer_id]
      exact (C x).property
    exact hc.map f
  have hconj := conjugations_eq hd hu (x := f (C x).val) fun z hz =>
    commute_of_commute_extendUnit (k := ℚ) (g γ)
      (commute_of_regularRational hD hγ) R z _ hz hx
  refine Eq.trans ?_ hconj
  apply Units.ext
  exact centralizerInclusion_congr e R (((τ γ).baseChange R).underlyingUnit x : R ⊗[ℚ] B γ)

end Langlands.Shimura.KottwitzGlobal
