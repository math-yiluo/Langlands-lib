import Langlands.Global.GeneralLinearResidualDatumInitialContour

/-! # Compact averaging for the initial Weyl integrals -/
noncomputable section
open MeasureTheory
open scoped NNReal
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open GeneralLinearGroupPoints
open Langlands.Analysis
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry

variable (F : Type) [Field F] [NumberField F]

attribute [local instance] Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearIsAffine Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearLocallyOfFiniteType
open Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable (a : ℕ)
local notation "G" => groupScheme (Fin (a + 1)) (CommRingCat.of F)
local notation "hGL" => isConnectedReductive_generalLinear F (Fin (a + 1))
local notation "N" => (a + 1)
variable {b : ℕ} (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
open GeneralLinearStandardFamily StandardParabolicFamily PrimitiveAdelicHeight
local notation "fam" => family F N
local notation "J" => blockIndex F N (cuspidalDatumShape d hd)
local notation "P" => StandardParabolicFamily.P (family F N) J
local notation "pJ" => StandardParabolicFamily.p (family F N) J
local notation "hK" => isIwasawaCompact_p F N J

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
open Langlands.Automorphic.GroupSchemeFunctions PositiveRealTorus
open CuspidalPairPoles (IsTrivialOnSplitCentre)
local notation "K" => standardCompactPoints F N
local notation "dK" => compactHaarProbability F G K (IsIwasawaCompact.isCompact hK)
local notation "dG" => normOneRationalQuotientHaarMeasure F G
local notation "Y" => (Fin b → ℝ)
local notation "X[" m "]" => (Fin m → ℝ)

theorem integral_weylHeightTest_swap (u : DatumCentreSpace d)
    {Ω₀ ι₀ : Type} [MeasurableSpace Ω₀] [Fintype ι₀] (ν₀ : Measure Ω₀) [SFinite ν₀]
    (τ : ι₀ → Equiv.Perm (Fin b)) (L : Ω₀ → ι₀ → DatumCentreSpace d → ℂ)
    (hint : ∀ i, Integrable (fun p : Ω₀ × DatumCentreSpace d => L p.1 i p.2)
      (ν₀.prod Measure.addHaar)) :
    (fun y z => ∫ k, ∑ i, conj (∫ x, L k i x *
      weylHeightTest (τ i) y z (datumCentrePoint d u x) ∂Measure.addHaar) ∂ν₀) =
    fun y z => ∑ i, conj (∫ x, (∫ k, L k i x ∂ν₀) *
      weylHeightTest (τ i) y z (datumCentrePoint d u x) ∂Measure.addHaar) := by
  funext y z
  let W (i : ι₀) (x : DatumCentreSpace d) :=
    weylHeightTest (τ i) y z (datumCentrePoint d u x)
  let g (i : ι₀) (k : Ω₀) (x : DatumCentreSpace d) := L k i x * W i x
  have hg (i : ι₀) : Integrable (Function.uncurry (g i)) ((ν₀).prod Measure.addHaar) := by
    have hW : Continuous (W i) := by
      apply (weylHeightTest_differentiable (τ i) y z).continuous.comp
      exact continuous_pi fun j => continuous_const.add
        ((Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_subtype_val)).mul
          continuous_const)
    have hm : AEStronglyMeasurable (fun p : Ω₀ × DatumCentreSpace d => W i p.2)
        (ν₀.prod Measure.addHaar) :=
      (hW.measurable.comp measurable_snd).aestronglyMeasurable
    have hb : ∀ᵐ p : Ω₀ × DatumCentreSpace d ∂ν₀.prod Measure.addHaar, ‖W i p.2‖ ≤ ‖W i 0‖ := by
      filter_upwards with p
      apply le_of_eq
      apply norm_weylHeightTest_eq
      intro j
      simp [datumCentrePoint]
    have hi := (hint i).mul_bdd hm hb
    exact hi
  have hcg (i : ι₀) : Integrable (fun k => conj (∫ x, g i k x ∂Measure.addHaar)) ν₀ := by
    have hi := (hg i).integral_prod_left
    exact hi.mono (Complex.continuous_conj.comp_aestronglyMeasurable hi.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ => le_of_eq (Complex.norm_conj _))
  change (∫ k, ∑ i, conj (∫ x, g i k x ∂Measure.addHaar) ∂ν₀) = _
  rw [integral_finsetSum _ (fun i _ => hcg i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_conj, integral_integral_swap (hg i)]
  simp only [g, W, integral_mul_const]

namespace DatumGramContour
variable {F a d hd} (C : DatumGramContour F a d hd)

/-- Integrability on the product of the standard compact subgroup and the
singleton centre space, before inserting any translation factors. -/
def IntegrableInitialKernel (φ : AdelicGL F N → ℂ) (f : Y → ℂ) (u : DatumCentreSpace d) : Prop :=
  ∀ i, Integrable (fun p : K × DatumCentreSpace d => C.initialKernel φ f u p.1 i p.2)
    ((dK).prod Measure.addHaar)

/-- Scalar obtained by integrating the initial kernel in the compact variable. -/
def averagedKernel (φ : AdelicGL F N → ℂ) (f : Y → ℂ) (u : DatumCentreSpace d)
    (i : Fin C.l) (x : DatumCentreSpace d) : ℂ := ∫ k, C.initialKernel φ f u k i x ∂dK

/-- The finite sum of Weyl integrals with the compact average in the kernel. -/
def averagedPairing (hc : C.HasCorootChart) (φ : AdelicGL F N → ℂ) (f : Y → ℂ)
    (u : DatumCentreSpace d) (y z : Y) : ℂ :=
  ∑ i, conj (∫ x, C.averagedKernel φ f u i x *
    weylHeightTest (C.weylOrder hc i) y z (datumCentrePoint d u x) ∂Measure.addHaar)

variable {φ : AdelicGL F (a + 1) → ℂ} {f : (Fin b → ℝ) → ℂ} {u : DatumCentreSpace d}

theorem integrable_averagedKernel (hint : C.IntegrableInitialKernel φ f u) (i : Fin C.l) :
    Integrable (C.averagedKernel φ f u i) Measure.addHaar :=
  (hint i).integral_prod_right

theorem initialPairing_eq_averagedPairing (hc : C.HasCorootChart)
    (hint : C.IntegrableInitialKernel φ f u) :
    C.initialPairing hc φ f u = C.averagedPairing hc φ f u := by
  exact integral_weylHeightTest_swap d u dK (C.weylOrder hc) (C.initialKernel φ f u) hint

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
