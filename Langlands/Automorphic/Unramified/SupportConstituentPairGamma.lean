import Langlands.Automorphic.AssociatedGammaAutomorphicFamily
import Langlands.Automorphic.IsobaricLocalSupport
import Langlands.Correspondence.AutomorphicGammaGerm
import Langlands.Global.CompletionPadicTower
import Langlands.Global.Factors.CuspidalPairPartialGammaReduction
import Langlands.Representation.RankinSelberg.SupportPairGammaOrder

/-! # Local gamma orders of automorphic pairs from supercuspidal supports

For the pair of global cuspidal realizations in an `AutomorphicTwistSetup` and a finite
place `v`, the order at `s = 0` of the local gamma factor at `v` is the number of pairs
`(x, y)` of the supercuspidal supports of the two local components with `x` the
contragredient of `y`, counted with multiplicity, when both supports consist of unitary
classes. The supports are taken over a p-adic field `K` identified with the completion
at `v`.
-/

noncomputable section

set_option autoImplicit false

universe uF uP uK uV

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Global.CompletionPadic
open Langlands.Global.CuspidalPairFunctionalEquation
open Langlands.Global.FunctionalEquationComparison
open Langlands.Global.HeckeFunctionalEquation
open Langlands.Correspondence Langlands.RankinSelberg Langlands.LocalFactor
open Langlands.VirtualRepresentation.PadicSupercuspidal (continuous_algEquiv)
open scoped Classical

variable {F : Type uF} [Field F] [NumberField F]

local instance supportPairRationalAddCommGroup (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
local instance supportPairContinuousAddCommGroup (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance supportPairSmoothAddCommGroup (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance supportPairFormAddCommGroup (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) :=
  Submodule.addCommGroup _
local instance supportPairLocalAddCommGroup {n : ℕ} {v : FinitePlace F}
    (A : LocalRealization F n v) :
    AddCommGroup A.Space := Submodule.addCommGroup _

variable [CompactSpace (AdeleQuotient F)]

set_option maxHeartbeats 1600000 in
/-- Let `ρA` and `ρB` be smooth representations of `GL_{r+1}(K)` and `GL_{t+1}(K)`,
for a p-adic field `K` identified with the completion at `v` by `α`, equivalent to the
pullbacks along `α` of the local components at `v` of the twisted first realization and
of the second realization of an `AutomorphicTwistSetup`. If `ρA` and `ρB` have
supercuspidal supports `sA` and `sB` consisting of unitarizable classes, then the order
at `s = 0` of the local gamma factor at `v` is the number of pairs `(x, y) ∈ sA × sB`
with `x = y^∨`, counted with multiplicity. -/
theorem _root_.Langlands.Global.CuspidalPairFunctionalEquation.AutomorphicTwistSetup.meromorphicOrderAt_zero_eq_supportCount
    {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)} {r t : ℕ}
    (D : AutomorphicTwistSetup.{uF, uP} ψ r t) (χ : HeckeCharacter F) (v : FinitePlace F)
    {p : ℕ} [Fact p.Prime] (hp : residuePrime v = p) (K : PadicField.{uK} p)
    (α : letI := (padicFieldAt v hp).algebra
      K.Carrier ≃ₐ[Padic p] (padicFieldAt v hp).Carrier)
    (ρA : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uK, max uK uV} ℂ (GeneralLinear (r + 1) K.Carrier))
    (ρB : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uK, max uK uV} ℂ (GeneralLinear (t + 1) K.Carrier))
    (sA sB : Multiset (Σ m : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K m.succPNat))
    (hsA : K.canonicalTopologicalData.IsSupercuspidalSupport ρA
      (sA.map (supercuspidalSupportDatum K)))
    (hsB : K.canonicalTopologicalData.IsSupercuspidalSupport ρB
      (sB.map (supercuspidalSupportDatum K)))
    (huA : letI := K.canonicalTopologicalData.topology
      ∀ x ∈ sA, GeneralLinear.SupercuspidalClass.IsUnitarizable x.2)
    (huB : letI := K.canonicalTopologicalData.topology
      ∀ x ∈ sB, GeneralLinear.SupercuspidalClass.IsUnitarizable x.2)
    (eA : letI := (padicFieldAt v hp).algebra
      letI := K.canonicalTopologicalData.topology
      letI := (padicFieldAt v hp).canonicalTopologicalData.topology
      Representation.Equiv
        ((((D.P.heckeDeterminantTwist χ).localComponent v).representation).comp
          (GeneralLinear.fieldEquiv (r + 1) α.toRingEquiv
            (continuous_algEquiv K (padicFieldAt v hp) α)
            (continuous_algEquiv (padicFieldAt v hp) K α.symm)).toMonoidHom)
        ρA.representation)
    (eB : letI := (padicFieldAt v hp).algebra
      letI := K.canonicalTopologicalData.topology
      letI := (padicFieldAt v hp).canonicalTopologicalData.topology
      Representation.Equiv
        (((D.P'.localComponent v).representation).comp
          (GeneralLinear.fieldEquiv (t + 1) α.toRingEquiv
            (continuous_algEquiv K (padicFieldAt v hp) α)
            (continuous_algEquiv (padicFieldAt v hp) K α.symm)).toMonoidHom)
        ρB.representation) :
    meromorphicOrderAt (D.localFactors χ (.inr v)).gamma 0 =
      (((sA.map fun x => ((sB.map fun y =>
          (⟨y.1, supercuspidalDual K y.2⟩ :
            Σ m : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K m.succPNat)).count x : ℤ)).sum :
        ℤ) : WithTop ℤ) := by
  subst hp
  let L := padicField v
  let T := L.canonicalTopologicalData
  let := T.topology
  let A := (D.P.heckeDeterminantTwist χ).localComponent v
  let B' := D.P'.localComponent v
  let c := D.twistedChoice χ
  let ν : PadicAbelian.SelfDualHaar T (c.additive v) := ⟨c.measure v, c.measure_spec v⟩
  have hTd := OperatorRealization.IsContragredientOf.heckeDeterminantTwist_inv D.hTd χ
  have hG := c.isPadicSymmetricGammaFactor hTd D.hTd' v
  let G := rationalGammaExpression (residueReflection L)
    (c.epsilon v).1 (c.epsilon v).2 (c.lPolynomial v) (c.dualLPolynomial v)
  have horder := supportPairGammaOrder_fieldEquiv K L α (c.additive v) ν ρA ρB sA sB
    hsA hsB huA huB A.representation B'.representation eA eB G hG
  have hPd0 : c.dualLPolynomial v ≠ 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, hL⟩ := c.dualLPolynomial_spec v
    exact hL.ne_zero
  have hEq := rationalSpectralValue_eventuallyEq_polynomialGammaExpression
    (residueCardinality v) (FinitePairFactorChoice.one_lt_residueCardinality v)
    (residueReflection L) (c.epsilon v).1 (coe_residueReflection L)
    (c.epsilon v).2 (c.lPolynomial v) (c.dualLPolynomial v) hPd0 0
  exact (meromorphicOrderAt_congr hEq).symm.trans horder

end Langlands.Automorphic.Unramified
