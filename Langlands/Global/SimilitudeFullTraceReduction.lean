import Langlands.Global.SimilitudeCovolumeKernelReduction
import Langlands.Global.SimilitudeFiniteKernelScale
import Langlands.BaseChange.TraceDistributionHaarScaling

noncomputable section

open MeasureTheory MeasureTheory.Measure Module NumberField Set
  Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Shimura
  Langlands.CentralSimple Langlands.CentralSimple.UnitaryPoints
  Langlands.GroupScheme Langlands.QuotientIntegration
open scoped ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace finiteAdelicBorel

open scoped CategoryTheory.MonObj

variable {B : Type} [Ring B] [Nontrivial B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]
variable {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ B)
  {σ : AlgebraInvolution ℚ B} {hσ : σ.IsSecondKind} {a : Bˣ} {ha : σ (a : B) = a}
  {Λ : Subring B} (C : σ.FiniteTwistTraceCylinders hσ a ha Λ)

local notation "τ" => AlgebraInvolution.hermitianTwist σ a ha
local notation "F" => AlgebraInvolution.rationalFixedCenter σ
local notation "E" => RationalCenter B

private local instance : FiniteDimensional F B := Module.Finite.of_restrictScalars_finite ℚ F B

local notation "U" => UnitaryAlgebra.groupScheme E (asFirstKind σ.overRationalFixedCenter)
local notation "U'" => UnitaryAlgebra.groupScheme E
  (asFirstKind (AlgebraInvolution.adjoint σ.overRationalFixedCenter a ha))
variable (hΛ : σ.IsStableOrder Λ)

/-- The special unitary trace measure with the finite order masses restored. -/
def FiniteTwistTraceCylinders.fullSpecialUnitaryTraceHaar : Measure (AdelicGroupPoints F U) :=
  C.kernelProductScale • C.specialUnitaryTraceHaar b hΛ

/-- The corresponding measure on the twisted group, using the common scale. -/
def FiniteTwistTraceCylinders.fullTwistSpecialUnitaryTraceHaar : Measure (AdelicGroupPoints F U') :=
  C.kernelProductScale • C.twistSpecialUnitaryTraceHaar b hΛ

set_option maxHeartbeats 1500000 in
/-- Equal counting quotient masses for the restored measures imply the
similitude comparison for any trace-compatible pair. -/
theorem FiniteTwistTraceCylinders.covolume_eq_of_fullSpecialUnitaryTrace
    {ζ : Measure (LeftQuotient (rationalSubgroup F U))}
    {ζ' : Measure (LeftQuotient (rationalSubgroup F U'))}
    (hζ : IsCompatible (rationalSubgroup F U) (C.fullSpecialUnitaryTraceHaar b hΛ)
      Measure.count ζ)
    (hζ' : IsCompatible (rationalSubgroup F U') (C.fullTwistSpecialUnitaryTraceHaar b hΛ)
      Measure.count ζ')
    (hζmass : ζ Set.univ = ζ' Set.univ)
    {m : Measure σ.SlicePoints} {m' : Measure (τ).SlicePoints}
    {ν : Measure (LeftQuotient σ.rationalSliceSubgroup)}
    {ν' : Measure (LeftQuotient (τ).rationalSliceSubgroup)}
    (hm : AreTraceCompatible σ (τ) m m')
    (hν : IsCompatible σ.rationalSliceSubgroup m Measure.count ν)
    (hν' : IsCompatible (τ).rationalSliceSubgroup m' Measure.count ν') :
    ν Set.univ = ν' Set.univ := by
  have hpos := (C.kernelProductScale_spec hΛ.fg hΛ.span).1
  have h₁ := hζ.smul_ambient (inv_ne_zero hpos.ne')
  have h₂ := hζ'.smul_ambient (inv_ne_zero hpos.ne')
  rw [fullSpecialUnitaryTraceHaar, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at h₁
  rw [fullTwistSpecialUnitaryTraceHaar, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at h₂
  refine C.covolume_eq_of_specialUnitaryTrace b hΛ h₁ h₂ ?_ hm hν hν'
  rw [Measure.coe_nnreal_smul_apply, Measure.coe_nnreal_smul_apply, hζmass]

set_option maxHeartbeats 2000000 in
/-- The order and the matching cylinders can be chosen from the trace
compatibility data before applying a special unitary quotient comparison. -/
theorem unitarySimilitudeInnerTwistCovolume_of_fullSpecialUnitaryTrace
    (hvol : ∀ (A : Type) [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A] [IsSimpleRing A]
      (ρ : AlgebraInvolution ℚ A) (hρ : ρ.IsSecondKind) (u : Aˣ) (hu : ρ (u : A) = u)
      (L : Subring A) (hL : ρ.IsStableOrder L) (D : ρ.FiniteTwistTraceCylinders hρ u hu L),
      (∀ v ∉ D.exceptional, D.twistLocalKernelOrderMass v = D.localKernelOrderMass v) →
      ∃ ζ ζ', IsCompatible (rationalSubgroup _ _) (D.fullSpecialUnitaryTraceHaar (finBasis ℚ A) hL)
        Measure.count ζ ∧
        IsCompatible (rationalSubgroup _ _) (D.fullTwistSpecialUnitaryTraceHaar (finBasis ℚ A) hL)
          Measure.count ζ' ∧ ζ Set.univ = ζ' Set.univ) :
    UnitarySimilitudeInnerTwistCovolumeStatement := by
  intro A _ _ _ _ ρ hρ u hu m m' ν ν' hm hν hν'
  have ht := hm
  obtain ⟨_, _, _, _, _, _, _, _, _, L, hL, _⟩ := ht
  obtain ⟨D, hD⟩ := exists_finiteTwistTraceCylinders_localKernelOrderMass_eq (σ := ρ)
    (hσ := hρ) (a := u) (ha := hu) (Λ := L) hL.fg hL.span
  obtain ⟨ζ, ζ', hζ, hζ', hmass⟩ := hvol A ρ hρ u hu L hL D hD
  exact D.covolume_eq_of_fullSpecialUnitaryTrace (finBasis ℚ A) hL hζ hζ' hmass hm hν hν'

end Langlands.Shimura.AlgebraInvolution
