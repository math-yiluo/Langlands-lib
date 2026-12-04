import Langlands.Automorphic.AssociatedGammaAutomorphicFamily
import Langlands.Automorphic.SupercuspidalComponentRepresentation
import Langlands.Automorphic.Unramified.IsobaricFiniteLocalConstituents
import Langlands.Correspondence.AutomorphicGammaGerm
import Langlands.Global.Factors.CuspidalPairPartialGammaReduction
import Langlands.Representation.RankinSelberg.UnitarySupercuspidalPairGammaOrder

/-! # Local gamma orders as equality indicators of constituent classes -/

noncomputable section

set_option autoImplicit false

universe uF uP

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Global.CompletionPadic
open Langlands.Global.CuspidalPairFunctionalEquation
open Langlands.Global.FunctionalEquationComparison
open Langlands.Global.HeckeFunctionalEquation
open Langlands.Correspondence Langlands.RankinSelberg Langlands.LocalFactor
open scoped Classical

variable {F : Type uF} [Field F] [NumberField F]

local instance pairGammaRationalAddCommGroup (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
local instance pairGammaContinuousAddCommGroup (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance pairGammaSmoothAddCommGroup (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance pairGammaFormAddCommGroup (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) :=
  Submodule.addCommGroup _
local instance pairGammaLocalAddCommGroup {n : ℕ} {v : FinitePlace F}
    (A : LocalRealization F n v) :
    AddCommGroup A.Space := Submodule.addCommGroup _

private theorem isSupercuspidal_padicObject {r : ℕ} {v : FinitePlace F}
    (A : LocalRealization F (r + 1) v) (hA : A.IsSupercuspidal) :
    letI := (padicField v).canonicalTopologicalData.topology
    GeneralLinear.IsSupercuspidal (A.padicObject hA.choose hA.choose_spec.choose).obj.representation := by
  have h := (A.isSupercuspidal_iff_representation.mp hA).2
  exact (iff_of_eq (congrArg
    (fun t : TopologicalSpace (FiniteCompletion F v) =>
      @GeneralLinear.IsSupercuspidal (FiniteCompletion F v) _ t (r + 1) _ _ _ A.representation)
    (completion_topology_eq v))).mp h

set_option maxHeartbeats 900000 in
private theorem isRankContragredient_iff_constituent_eq {r t : ℕ} {v : FinitePlace F}
    (A : LocalRealization F (r + 1) v) (B B' : LocalRealization F (t + 1) v)
    (hB : letI := (padicField v).canonicalTopologicalData.topology
      letI := (padicField v).canonicalGeneralLinearTopology (t + 1)
      letI := (padicField v).canonicalGeneralLinearTopologicalGroup (t + 1)
      Nonempty (B.representation.Equiv (smoothContragredient B'.representation))) :
    IsRankContragredient (F := padicField v) A.representation B'.representation ↔
      (⟨r, A.isoClass⟩ : FiniteLocalConstituentClass v) = ⟨t, B.isoClass⟩ := by
  constructor
  · rintro ⟨h, he⟩
    subst t
    obtain ⟨e⟩ := he
    obtain ⟨b⟩ := hB
    exact congrArg (Sigma.mk r) ((A.isoClass_eq_iff B).mpr ⟨e.trans b.symm⟩)
  · intro h
    have hr : r = t := congrArg Sigma.fst h
    subst t
    have he : A.isoClass = B.isoClass := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    obtain ⟨e⟩ := (A.isoClass_eq_iff B).mp he
    obtain ⟨b⟩ := hB
    exact ⟨rfl, ⟨e.trans b⟩⟩

variable [CompactSpace (AdeleQuotient F)]

set_option maxHeartbeats 1600000 in
/-- The order at zero of the finite gamma factor of a pair of unitary
supercuspidal components is the indicator that the twisted first component
and the dual of the second have equal rank-tagged smooth classes. -/
theorem _root_.Langlands.Global.CuspidalPairFunctionalEquation.AutomorphicTwistSetup.meromorphicOrderAt_zero_eq_constituent
    {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)} {r t : ℕ}
    (D : AutomorphicTwistSetup.{uF, uP} ψ r t) (χ : HeckeCharacter F) (v : FinitePlace F)
    (hA : ((D.P.heckeDeterminantTwist χ).localComponent v).IsSupercuspidal)
    (hB' : (D.P'.localComponent v).IsSupercuspidal)
    (huA : IsUnitarizable ((D.P.heckeDeterminantTwist χ).localComponent v).representation)
    (huB' : IsUnitarizable (D.P'.localComponent v).representation) :
    meromorphicOrderAt (D.localFactors χ (.inr v)).gamma 0 =
      if (⟨r, ((D.P.heckeDeterminantTwist χ).localComponent v).isoClass⟩ :
          FiniteLocalConstituentClass v) = ⟨t, (D.Pd'.localComponent v).isoClass⟩
      then 1 else 0 := by
  let L := padicField v
  let T := L.canonicalTopologicalData
  let := T.topology
  let A := (D.P.heckeDeterminantTwist χ).localComponent v
  let B' := D.P'.localComponent v
  let c := D.twistedChoice χ
  let ν : PadicAbelian.SelfDualHaar T (c.additive v) := ⟨c.measure v, c.measure_spec v⟩
  let π : GeneralLinear.SupercuspidalRep.{uF, uF} (F := L.Carrier) (n := r + 1) :=
    ⟨(A.padicObject hA.choose hA.choose_spec.choose).obj, hA.choose, isSupercuspidal_padicObject A hA⟩
  let σ : GeneralLinear.SupercuspidalRep.{uF, uF} (F := L.Carrier) (n := t + 1) :=
    ⟨(B'.padicObject hB'.choose hB'.choose_spec.choose).obj, hB'.choose,
      isSupercuspidal_padicObject B' hB'⟩
  have hTd := OperatorRealization.IsContragredientOf.heckeDeterminantTwist_inv D.hTd χ
  have hG := c.isPadicSymmetricGammaFactor hTd D.hTd' v
  let G := rationalGammaExpression (residueReflection L)
    (c.epsilon v).1 (c.epsilon v).2 (c.lPolynomial v) (c.dualLPolynomial v)
  have horder := (unitarySupercuspidalPairGammaOrder (residuePrime v) L (c.additive v)
    ν r t π σ huA huB' G hG).2.2
  have hPd0 : c.dualLPolynomial v ≠ 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, hL⟩ := c.dualLPolynomial_spec v
    exact hL.ne_zero
  have hEq := rationalSpectralValue_eventuallyEq_polynomialGammaExpression
    (residueCardinality v) (FinitePairFactorChoice.one_lt_residueCardinality v)
    (residueReflection L) (c.epsilon v).1 (coe_residueReflection L)
    (c.epsilon v).2 (c.lPolynomial v) (c.dualLPolynomial v) hPd0 0
  have hDual := cuspidalContragredientLocalCompatibility F t D.T' D.Td' D.hTd'
    D.P' D.Pd' v (D.h' v).1 (D.h' v).2 (D.hd' v).1 (D.hd' v).2
  exact (meromorphicOrderAt_congr hEq).symm.trans
    (horder.trans (if_congr (isRankContragredient_iff_constituent_eq
      A (D.Pd'.localComponent v) B' hDual) rfl rfl))

end Langlands.Automorphic.Unramified
