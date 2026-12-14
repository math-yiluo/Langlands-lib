import Langlands.BaseChange.Unitary.SimilitudeEllipticExtraction
import Langlands.BaseChange.Unitary.SimilitudeFiniteSectorTraceReplacementProof
import Langlands.BaseChange.Unitary.SimilitudeGlobalTraceInputsOfCutoff

/-! # Spherical trace comparison by summing projected comparisons -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open Langlands.Shimura (CompactOpenLevel)
open Langlands.Shimura.KottwitzLocal (ConjugacyRepresentatives)
open scoped BigOperators CategoryTheory.MonObj CompactlySupported ENNReal NNReal Topology

namespace Langlands.BaseChange.Unitary
variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus D.basis s
local notation "iH" => restrictedScalarTorus D.basis s L
local notation "τ" => unitGaloisAut k L G D.generator

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [NeZero n]
  (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

/-- One pair of projected trace functionals at fixed levels, with finite local
expansions. Matched elementary tests are realized by fully matched global tests. -/
structure SimilitudeProjectedTracePair where
  JF : CompactOpenLevel E.base.G
  JL : CompactOpenLevel E.upper.G
  continuousAction : Continuous E.action
  levels : SimilitudeHyperspecialElementaryPairs E JF JL continuousAction
  traceF : SchwartzBruhat E.base.G → ℂ
  traceL : SchwartzBruhat E.upper.G → ℂ
  t : SimilitudeFiniteTraceSpectrum E
  normalized : t.IsNormalized
  lowerExpansion : ∀ f ∈ Hecke.TestFunction.biInvariant JF.subgroup JF.subgroup,
    traceF f = ∑ i, t.lowerCoefficient i *
      Character.distribution E.base.normalizedHaar (t.lower i).ρ (t.lowerAdmissible i) f
  upperExpansion : ∀ φ ∈ Hecke.TestFunction.biInvariant JL.subgroup JL.subgroup,
    traceL φ = ∑ j, t.upperCoefficient j *
      twistedDistribution E.upper.normalizedHaar ((t.upper j).ρ.comp SemidirectProduct.inl)
        (t.upperAdmissible j) ((t.upper j).ρ (SemidirectProduct.inr (cyclicGenerator E.degree))) φ
  elementary : ∀ (p : SimilitudeElementaryParameter E), p.IsRegular →
    ∀ (hoF : IsOpen (elementarySupport E.base.K p.leviF p.base.t.val 1))
      (hoL : IsOpen (elementarySupport E.upper.K p.leviL p.upper.t.val E.action)),
      RegularStableMatching E (elementaryFunction p E.base.K hoF)
        (twistedElementaryFunction p E.upper.K continuousAction hoL) →
      ∃ (d : SimilitudeTraceNormalization k G iG) (d' : SimilitudeTraceNormalization k H iH)
        (σ : SimilitudeTwistNormalization k H iH τ) (S : Finset (Langlands.Global.FinitePlace k))
        (U : SimilitudeTensorLevel k G S) (W : SimilitudeTensorLevel k H S)
        (f : SimilitudeTensorTest k G U) (φ : SimilitudeTensorTest k H W)
        (a : SimilitudeGlobalArchimedeanCharts D),
        SimilitudeDiagonalHaarComparison D d d' ∧ Nonempty (SimilitudeGlobalFiniteMatch D f φ) ∧
        SimilitudeArchimedeanMatch D a f φ ∧
        traceF (elementaryFunction p E.base.K hoF) =
          operatorTrace (similitudeIntegratedAction k G iG d f.global) ∧
        traceL (twistedElementaryFunction p E.upper.K continuousAction hoL) =
          operatorTrace ((similitudeIntegratedAction k H iH d' φ.global).comp
            (similitudeTwistAction k H iH σ))


/-- Apply the global trace comparison only to the elementary realizations.
The normalized finite expansions then extend the identity to spherical pairs. -/
theorem SimilitudeProjectedTracePair.spherical
    (hTrace : SimilitudeStableBaseChangeTraceComparison D)
    (hReplace : UnramifiedSimilitudeSphericalTraceReplacement.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0} E)
    (P : SimilitudeProjectedTracePair D E)
    (f : SchwartzBruhat E.base.G) (φ : SchwartzBruhat E.upper.G) (h : IsNormPair E f φ) :
    P.traceL φ = similitudeTraceComparisonScalar n l * P.traceF f := by
  refine similitudeFiniteSectorTraceReplacement E P.traceF P.traceL _ hReplace
    P.JF P.JL P.continuousAction P.levels P.t P.normalized P.lowerExpansion P.upperExpansion
    ?_ f φ h
  intro p hp hoF hoL
  obtain ⟨_, _, _, _, hm⟩ := P.levels.2.2.2 p hp
  obtain ⟨d, d', σ, S, U, W, u, v, a, hd, ht, ha, hF, hL⟩ := P.elementary p hp hoF hoL hm
  rw [hF, hL]
  exact hTrace.2 d d' σ hd S U W u v a ht ha

/-- A summable decomposition into projected pairs suffices for the identity
on the original isolating tests. -/
theorem SimilitudeIsolatingTests.tracePairIdentity_of_projected
    (hTrace : SimilitudeStableBaseChangeTraceComparison D)
    (hReplace : UnramifiedSimilitudeSphericalTraceReplacement.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0} E)
    {g : RationalGroupPoints k G} (A : SimilitudeIsolatingTests D g)
    (f : SchwartzBruhat E.base.G) (φ : SchwartzBruhat E.upper.G) (h : IsNormPair E f φ)
    {I : Type} (P : I → SimilitudeProjectedTracePair D E)
    (hF : HasSum (fun i => (P i).traceF f)
      (operatorTrace (similitudeIntegratedAction k G iG A.d A.f.global)))
    (hL : HasSum (fun i => (P i).traceL φ)
      (operatorTrace ((similitudeIntegratedAction k H iH A.d' A.φ.global).comp
        (similitudeTwistAction k H iH A.σ)))) :
    SimilitudeTracePairIdentity D A.d A.d' A.σ A.f.global A.φ.global := by
  have he : (fun i => (P i).traceL φ) =
      (fun i => similitudeTraceComparisonScalar n l * (P i).traceF f) :=
    funext fun i => SimilitudeProjectedTracePair.spherical D E hTrace hReplace (P i) f φ h
  rw [he] at hL
  exact hL.unique (hF.mul_left _)

/-- Assemble the isolated trace pair from the prescribed coordinates, the elliptic
cutoff and a convergent decomposition into the projected functionals. -/
def SimilitudeIsolatingTests.toIsolatedTracePair
    (hTrace : SimilitudeStableBaseChangeTraceComparison D)
    (hReplace : UnramifiedSimilitudeSphericalTraceReplacement.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0} E)
    (Q : SimilitudeRealizedLocalComparison D E)
    {g : RationalGroupPoints k G} (A : SimilitudeIsolatingTests D g)
    (f : SchwartzBruhat E.base.G) (φ : SchwartzBruhat E.upper.G) (h : IsNormPair E f φ)
    (hmu : Q.baseHaar = A.U.localMeasure D.v₀) (hnu : Q.upperHaar = A.W.localMeasure D.v₀)
    (hf : A.f.atFinite D.v₀ ∘ Q.base = ⇑f) (hφ : A.φ.atFinite D.v₀ ∘ Q.upper = ⇑φ)
    {I : Type} (P : I → SimilitudeProjectedTracePair D E)
    (hF : HasSum (fun i => (P i).traceF f)
      (operatorTrace (similitudeIntegratedAction k G iG A.d A.f.global)))
    (hL : HasSum (fun i => (P i).traceL φ)
      (operatorTrace ((similitudeIntegratedAction k H iH A.d' A.φ.global).comp
        (similitudeTwistAction k H iH A.σ)))) : SimilitudeIsolatedTracePair D E Q g f φ :=
  ⟨A, hmu, hnu, hf, hφ,
    similitudeGlobalTraceInputsOfCutoff D A.d A.d' A.σ A.S A.U A.W A.f A.φ
      A.finiteMatch.retained.2.1 A.finiteMatch.cutoff,
    SimilitudeIsolatingTests.tracePairIdentity_of_projected D E hTrace hReplace A f φ h P hF hL⟩

end Langlands.BaseChange.Unitary
