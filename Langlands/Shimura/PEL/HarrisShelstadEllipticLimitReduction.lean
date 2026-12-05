import Langlands.Shimura.PEL.HarrisRegularEllipticApproximation
import Langlands.Shimura.PEL.HarrisShelstadEllipticLimit
import Langlands.Shimura.PEL.HarrisKottwitzStableClassEnumeration
import Langlands.Shimura.Coefficients.AlgebraicOrbitContinuityProof
import Langlands.Shimura.Coefficients.AlgebraicTopology

/-! # The elliptic limit step for the Harris group from Shelstad's limit formula -/

noncomputable section

open Algebra NumberField Filter MeasureTheory MeasureTheory.Measure
open scoped Classical TensorProduct Topology

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- Kottwitz's sign of the compact inner form squares to `1`. -/
theorem compactFormSign_mul_self (γ : G) : compactFormSign D C γ * compactFormSign D C γ = 1 := by
  unfold compactFormSign
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

section Trace

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

omit [IsScalarTower E F A] in
/-- The character `g ↦ tr ξ(g)` of the coefficient representation is continuous on the
real points. -/
theorem continuous_trace_coefficientRepresentation [FiniteDimensional L W] :
    Continuous fun g : G => LinearMap.trace ℂ (ℂ ⊗[L] W) (D.coefficientRepresentation ρ g) := by
  let _ : Module.Finite ℚ A := D.finite_rat
  let V := ℂ ⊗[L] W
  let _ : TopologicalSpace V := moduleTopology ℂ V
  let j := (Algebra.ofId ℝ ℂ).restrictScalars ℚ
  have hchange : Continuous (AlgebraInvolution.pointsMap σ j) :=
    AlgebraInvolution.continuous_pointsMap σ j Complex.continuous_ofReal
  have htower : Continuous (AlgebraInvolution.towerPoints σ L ℂ) :=
    AlgebraInvolution.continuous_towerPoints σ L ℂ
  have hv (y : V) : Continuous fun g : G => D.coefficientRepresentation ρ g y :=
    (ρ.continuous_act y).comp (htower.comp hchange)
  let b := Module.finBasis ℂ V
  have htr (g : G) : LinearMap.trace ℂ V (D.coefficientRepresentation ρ g) =
      ∑ i, b.coord i (D.coefficientRepresentation ρ g (b i)) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
    simp only [Matrix.diag, LinearMap.toMatrix_apply, Module.Basis.coord_apply]
  refine (continuous_finsetSum Finset.univ fun i _ =>
    (IsModuleTopology.continuous_of_linearMap (b.coord i)).comp (hv (b i))).congr ?_
  intro g
  exact (htr g).symm

end Trace

section Reduction

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- Shelstad's limit formula for the Harris group implies the elliptic limit step of
Kottwitz's Lemma 3.1 for every finite-dimensional coefficient. -/
def HarrisShelstadEllipticLimitReductionStatement [FiniteDimensional L W] : Prop :=
  HarrisShelstadEllipticLimitStatement D C → HarrisStableOrbitalEllipticLimitStatement D C ρ

theorem harrisShelstadEllipticLimitReduction [FiniteDimensional L W] :
    HarrisShelstadEllipticLimitReductionStatement D C ρ := by
  intro hS
  let _ : Module.Finite ℚ A := D.finite_rat
  intro χ μ hμ f hf γ₀ hγ₀ e₀ M₀
  obtain ⟨γ, hreg, hell, hmult, hlim⟩ := exists_regular_elliptic_tendsto D C γ₀ hγ₀ e₀
  let M : ∀ k, StableClassMeasures D C μ (γ k) := fun k =>
    (harrisKottwitzStableClassMeasures D C μ hμ (γ k) (hreg k).isSemisimple).some
  have hlimit := hS χ μ hμ f (HasRegularStableOrbitalValues.nonEllipticVanishing D C ρ hf)
    γ₀ hγ₀ e₀ M₀ γ hreg hell M hmult hlim
  have hval : (fun k => ((((M k).compactForm (hell k)).measure Set.univ).toReal : ℂ) *
      stableOrbitalIntegral D C (M k) f.toFun) =
      fun k => LinearMap.trace ℂ (ℂ ⊗[L] W) (D.coefficientRepresentation ρ (γ k)) := by
    funext k
    have hvol : ((((M k).compactForm (hell k)).measure Set.univ).toReal : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ((M k).compactForm (hell k)).volume_pos.ne'
    rw [(hf (γ k) (hreg k) (M k)).2 (hell k),
      compactFormSign_eq_one_of_isRegularSemisimple D C (hreg k), one_mul]
    field_simp
  rw [hval] at hlimit
  have htr := ((continuous_trace_coefficientRepresentation D ρ).tendsto γ₀).comp hlim
  have heq := tendsto_nhds_unique hlimit htr
  have hvol₀ : (((M₀.compactForm e₀).measure Set.univ).toReal : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (M₀.compactForm e₀).volume_pos.ne'
  have hcs := compactFormSign_mul_self D C γ₀
  rw [← heq, eq_div_iff hvol₀]
  linear_combination (-((((M₀.compactForm e₀).measure Set.univ).toReal : ℂ) *
    stableOrbitalIntegral D C M₀ f.toFun)) * hcs

end Reduction

end Langlands.Shimura.KottwitzReal
