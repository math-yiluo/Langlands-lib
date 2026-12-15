import Langlands.Shimura.Unitary.HarrisClozelRealBaseFactorization
import Langlands.BaseChange.TraceDistributionHaarScaling
import Langlands.BaseChange.TwistedCharacter.EquivariantLine
import Langlands.BaseChange.TwistedLocalGroupTransport

/-! # Nonvanishing of the regrouped compression trace -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

open NumberField MeasureTheory Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula Langlands.TraceFormula.L2Factorization
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Shimura.HarrisClozel

open Langlands.BaseChange Langlands.HarmonicAnalysis

section Haar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] [SecondCountableTopology G]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
  {S : Module.End ℂ V} {ha : IsAdmissible ρ} {f : SchwartzBruhat G}
  {m : Measure G} [m.IsHaarMeasure]

/-- The nonvanishing test is independent of the normalization of Haar measure. -/
theorem twistedDistribution_ne_zero_of_haar (ν : Measure G) [ν.IsHaarMeasure]
    (h : twistedDistribution m ρ ha S f ≠ 0) : twistedDistribution ν ρ ha S f ≠ 0 := by
  intro hz
  apply h
  have he (ν₀ : Measure G) [ν₀.IsHaarMeasure] (r : NNReal) (he : ν₀ = r • ν) :
      twistedDistribution ν₀ ρ ha S f = 0 := by
    subst ν₀
    rw [twistedDistribution_smul_measure, hz, mul_zero]
  exact he m _ (Measure.isMulLeftInvariant_eq_smul _ _)

end Haar

variable {E F A : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [FiniteDimensional E A]
  [IsTotallyReal E] [IsTotallyComplex F] [Algebra.IsQuadraticExtension E F]
  {r : ℕ} {D : CentralSimpleUnitaryData E F A (r + 1)}
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis
open Langlands.TraceFormula.RestrictedTensor
open scoped Classical

attribute [local instance] placeGroupPoints_totallyDisconnectedSpace

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Ge" => divisionGroup (E := E) (A := A)
local notation "regroup" => divisionRealBaseAdelicEquiv (E := E) (F := F) (A := A)
local notation "L2d" => Lp ℂ 2 (canonicalMeasure F Gd)
local notation "Inf" => InfiniteAdelicGroupPoints E Ge

namespace RealBaseFactor

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {R : RealBaseAction D H} {v : Global.FinitePlace E} (M : RealBaseFactor R v)

local notation "Gv" => PlaceGroupPoints E Ge (Sum.inr v)

/-- The chosen twisting isomorphism has nonzero distribution on the local test. -/
def Detects (f : SchwartzBruhat Gv) : Prop :=
  twistedDistribution Measure.haar M.ρ M.occurs.1 M.S.toLinearMap f ≠ 0

/-- A nonzero trace survives the normalization of the local intertwiner on the fixed line. -/
theorem Detects.ne_zero {M : RealBaseFactor R v} {f : SchwartzBruhat Gv} (h : M.Detects f)
    (m : Measure Gv) [m.IsHaarMeasure] (I : Module.End ℂ M.V) (hi : Function.Bijective I)
    (ht : ∀ g x, I (M.ρ g x) = M.ρ (divisionRealBaseLocalTwist D (.inr v) g) (I x)) :
    twistedDistribution m M.ρ M.occurs.1 I f ≠ 0 := by
  let θ := (divisionRealBaseLocalTwist D (.inr v)).toMulEquiv
  let J : M.ρ.Equiv (M.ρ.comp θ.toMonoidHom) :=
    .mk (LinearEquiv.ofBijective I hi) (fun g => LinearMap.ext (ht g))
  let S : M.ρ.Equiv (M.ρ.comp θ.toMonoidHom) :=
    .mk M.S (fun g => LinearMap.ext (M.occurs.2.2.2 g))
  obtain ⟨a, ha⟩ := exists_twistedDistribution_eq_smul_of_equiv m θ M.occurs.1
    M.occurs.2.1 M.occurs.1 (Representation.Equiv.refl M.ρ) J S
  intro hz
  unfold Detects at h
  apply twistedDistribution_ne_zero_of_haar m h
  change twistedDistribution m M.ρ M.occurs.1 S.toLinearMap f = 0
  rw [ha, LinearMap.smul_apply]
  change a • twistedDistribution m M.ρ M.occurs.1 I f = 0
  rw [hz, smul_zero]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] [SecondCountableTopology G]
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (e : PlaceGroupPoints E (divisionGroup (E := E) (A := A)) (.inr v) ≃ₜ* G)
  (ρ : Representation ℂ G V) (S : V ≃ₗ[ℂ] V)
  (ho : IsTwistedOccurrence R.π (ofPlace E (divisionGroup (E := E) (A := A)) (.inr v))
    (divisionRealBaseLocalTwist D (.inr v)) (ρ.comp e.toMulEquiv.toMonoidHom) S)

/-- Package a twisted occurrence written in local coordinates. -/
def ofChart : RealBaseFactor R v := ⟨ModuleCat.of ℂ V, ρ.comp e.toMulEquiv.toMonoidHom, S, ho⟩

/-- Pull a nonvanishing test back from a model of the local group. -/
theorem detects_ofChart (ha : IsAdmissible ρ) (m : Measure G) [m.IsHaarMeasure]
    (f : SchwartzBruhat G) (hf : twistedDistribution m ρ ha S.toLinearMap f ≠ 0) :
    (ofChart e ρ S ho).Detects (Hecke.TestFunction.pullback e.toHomeomorph f) := by
  have : (Measure.map e Measure.haar).IsHaarMeasure := e.isHaarMeasure_map Measure.haar
  change twistedDistribution Measure.haar (ρ.comp e.toMonoidHom) ho.1 S.toLinearMap
    (Hecke.TestFunction.pullback e.toHomeomorph f) ≠ 0
  have he : Hecke.TestFunction.pullback e.symm.toHomeomorph
      (Hecke.TestFunction.pullback e.toHomeomorph f) = f := by
    ext x
    change f (e (e.symm x)) = f x
    rw [ContinuousMulEquiv.apply_symm_apply]
  rw [twistedDistribution_comp_equiv e Measure.haar ρ ha ho.1, he]
  exact twistedDistribution_ne_zero_of_haar _ hf

end RealBaseFactor

variable {hCST : CentralSplitTorusCharacterStatement.{0}}
  {hG : IsConnectedReductive (divisionGroup (E := F) (A := A))}
  (T : Subrepresentation (canonicalL2RightAction F (divisionGroup (E := F) (A := A)) hCST hG))
  (hd : D.IsDivision) (hT : IsUniqueClosedCopy T) (hs : IsInvolutionStable D T.toRepresentation)
  (L : ∀ v, RealBaseFactor (divisionRealBaseSummand T D hd hT hs) v)
  (U : ∀ w : Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F
    (divisionGroup (E := F) (A := A)) (.inr w)))
  (μp : ∀ v : Global.FinitePlace E, Measure (PlaceGroupPoints E
    (divisionGroup (E := E) (A := A)) (.inr v)))
  [∀ v, (μp v).IsHaarMeasure]
  (μinf : Measure (InfiniteAdelicGroupPoints E (divisionGroup (E := E) (A := A))))

local notation "K" => divisionRealBaseLevel (E := E) U

variable {T hd hT hs L U μp μinf}

/-- A product of detecting finite tests and a nonzero twisted infinite trace detects the
original closed CM summand. -/
theorem RealBaseFactorization.compressionWeight_ne_zero
    (W : RealBaseFactorization D T hd hT hs L U μp μinf)
    (s : Finset (Global.FinitePlace E)) (hsb : W.bad ⊆ s)
    (φ : Inf → ℂ) (hφ : Integrable φ μinf)
    (hop : IsTraceClass (integratedIsometricAction μinf W.σ W.norm W.meas φ hφ))
    (hn : operatorTrace (integratedIsometricAction μinf W.σ W.norm W.meas φ hφ ∘L W.J) ≠ 0)
    (fs : ∀ v : Global.FinitePlace E, SchwartzBruhat (PlaceGroupPoints E Ge (.inr v)))
    (hfs : ∀ v ∈ s, (L v).Detects (fs v))
    (f : AdelicGroupPoints F Gd → ℂ) (hf : Integrable f Measure.haar)
    (he : f = L2Factorization.restrictedTest E Ge K φ fs s ∘ regroup)
    (ht : IsTraceClass (canonicalIntegratedAction F Gd hG f hf ∘L
      (divisionCanonicalTwistIsometry D hd hG).toContinuousLinearEquiv.toContinuousLinearMap)) :
    letI := hT.1.2.1.completeSpace_coe
    compressionWeight hG (divisionCanonicalTwistIsometry D hd hG).toContinuousLinearEquiv.toContinuousLinearMap
        f hf T.toSubmodule ≠ 0 := by
  let _ := hT.1.2.1.completeSpace_coe
  rw [W.trace s hsb φ hφ hop fs f hf he ht]
  exact mul_ne_zero (mul_ne_zero W.ne_zero hn) (Finset.prod_ne_zero_iff.mpr fun v hv =>
    (hfs v hv).ne_zero (μp v) (W.I v) (W.bijectiveAt v) (W.intertwineAt v))

end Langlands.Shimura.HarrisClozel
