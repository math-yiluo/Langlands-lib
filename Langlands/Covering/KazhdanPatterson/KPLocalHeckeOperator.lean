import Langlands.Covering.KazhdanPatterson.KPAdelicDiscreteSpectrum
import Langlands.Representation.Unitary.DiscretePartHilbertSum
import Langlands.TraceFormula.RestrictedTensor.LocalOperator

/-! # Local Hecke action on an isotypic subspace of the KP quotient -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Global Langlands.Analysis Langlands.TraceFormula
open Langlands.HarmonicAnalysis

attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]

variable {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)

local notation "H" => Lp ℂ 2 ν
local notation "π" => kpL2RightAction ν hν

private def rightActionCLM : D.cocycle.Extension →* (H →L[ℂ] H) where
  toFun g := (kpL2RightTranslate ν hν g).toContinuousLinearMap
  map_one' := by ext1 x; exact LinearMap.congr_fun (map_one π) x
  map_mul' g g' := by ext1 x; exact LinearMap.congr_fun (map_mul π g g') x

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  (μ : Measure G) [μ.IsHaarMeasure] (j : G →* D.cocycle.Extension)
  (hc : ∀ x, Continuous fun g => kpL2RightAction ν hν (j g) x)

/-- Integrate a local test against right translations along a homomorphism to
the adelic cover. -/
def kpLocalHeckeOperator (f : SchwartzBruhat G) : H →L[ℂ] H :=
  RestrictedTensor.heckeOperator μ (rightActionCLM hν) j
    (fun g x => (kpL2RightTranslate ν hν g).norm_map x) hc f

local notation "Y" => kpLocalHeckeOperator hν μ j hc

omit [IsTopologicalGroup G] in
theorem kpLocalHeckeOperator_projection (f : SchwartzBruhat G)
    (X : Submodule ℂ H) [CompleteSpace X] (hX : ∀ g, ∀ x ∈ X, π g x ∈ X) (x : H) :
    X.starProjection (Y f x) = Y f (X.starProjection x) := by
  change X.starProjection (∫ g, f g • π (j g) x ∂μ) = ∫ g, f g • π (j g) (X.starProjection x) ∂μ
  have hi : Integrable (fun g => f g • π (j g) x) μ :=
    IsotypicTrace.testFunction_orbit_integrable ((rightActionCLM hν).comp j) μ hc f x
  rw [← X.starProjection.integral_comp_comm hi]
  congr 1
  funext g
  rw [map_smul, starProjection_map_comm π (fun a z => (kpL2RightTranslate ν hν a).norm_map z) hX]

variable (U : OpenSubgroup G) (hU : IsCompact (U : Set G))

local notation "eU" => Hecke.HeckeAlgebra.normalizedIndicator μ U hU
local notation "TF" => Hecke.HeckeAlgebra.toTestFunction μ

/-- A normalized subgroup average fixes vectors invariant under that subgroup. -/
theorem kpLocalHeckeOperator_average {x : H} (hx : ∀ g ∈ U, π (j g) x = x) :
    Y (TF eU) x = x := by
  change (∫ g, eU g • π (j g) x ∂μ) = x
  have he : (fun g => eU g • π (j g) x) = (U : Set G).indicator
      (fun _ => (μ.real (U : Set G) : ℂ)⁻¹ • x) := by
    funext g
    rw [Hecke.HeckeAlgebra.normalizedIndicator_apply]
    by_cases h : g ∈ (U : Set G)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, hx g h, mul_one]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero, zero_smul]
  rw [he, integral_indicator_const _ U.isOpen.measurableSet, ← smul_assoc, Complex.real_smul,
    mul_inv_cancel₀ (Hecke.HeckeAlgebra.compactOpen_complex_mass_ne_zero μ U hU), one_smul]

local notation "CF" => Hecke.HeckeAlgebra.Corner.toHeckeAlgebra μ U hU

/-- A scalar on the smooth compact-open corner acts by the same scalar on
fixed vectors in the entire isotypic subspace, even for infinite multiplicity. -/
theorem IsKPL2RightTranslationIsotypic.heckeOperator_scalar
    {W : Type*} [AddCommGroup W] [Module ℂ W] {τ : Representation ℂ G W}
    {X : Submodule ℂ H} (h : IsKPL2RightTranslationIsotypic ν hν τ j X) (hτ : IsSmooth τ)
    (f : Hecke.HeckeAlgebra.Corner μ U hU) (z : ℂ)
    (hz : ∀ w, Hecke.cornerAction μ τ hτ U hU f w = z • w)
    {x : H} (hx : x ∈ X) (hfix : ∀ g ∈ U, π (j g) x = x) :
    Y (TF (CF f)) x = z • x := by
  have hs (w : W) : Hecke.heckeAction μ τ hτ (CF f) w = z • Hecke.heckeAction μ τ hτ eU w := by
    have he : CF f * eU = CF f := Hecke.HeckeAlgebra.mul_normalizedIndicator_of_rightInvariant
      μ U hU _ (fun k a => Hecke.HeckeAlgebra.Corner.rightInvariant μ U hU f k a)
    rw [← he, map_mul, Module.End.mul_apply]
    exact congrArg Subtype.val (hz ⟨_, Hecke.heckeAction_normalizedIndicator_mem μ τ hτ U hU w⟩)
  let L := Y (TF (CF f)) - z • Y (TF eU)
  have hker : X ≤ LinearMap.ker L.toLinearMap := by
    refine h.2.trans (Submodule.topologicalClosure_minimal _ ?_ L.isClosed_ker)
    refine iSup_le fun T => iSup_le fun hT => ?_
    rintro _ ⟨w, rfl⟩
    have he (a : Hecke.HeckeAlgebra μ) : Y (TF a) (T w) = T (Hecke.heckeAction μ τ hτ a w) :=
      RestrictedTensor.heckeOperator_occurrence μ (rightActionCLM hν) j
        (fun g y => (kpL2RightTranslate ν hν g).norm_map y) hc hτ hT.2 (TF a) w
    change Y (TF (CF f)) (T w) - z • Y (TF eU) (T w) = 0
    rw [he, hs, map_smul, he, sub_self]
  have hv : Y (TF (CF f)) x - z • Y (TF eU) x = 0 := hker hx
  rw [kpLocalHeckeOperator_average hν μ j hc U hU hfix] at hv
  exact sub_eq_zero.mp hv

end Langlands.KazhdanPatterson
