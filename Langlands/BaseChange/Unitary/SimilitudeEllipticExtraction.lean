import Langlands.BaseChange.Unitary.SimilitudeRationalFibreSums
import Langlands.BaseChange.Unitary.SimilitudeIsolatingTests
import Langlands.BaseChange.Unitary.SimilitudeRationalNormApproximation
import Langlands.BaseChange.Unitary.SimilitudeStabilizingNorm

/-! # Elliptic extraction from isolated rational trace comparisons -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 150000

open Langlands.GroupScheme Langlands.Shimura Langlands.Shimura.FiniteUnitary
open Langlands.Global NumberField _root_.Algebra Langlands.TraceFormula MeasureTheory
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary
open Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "G₀" => globalSimilitudeGroup D.basis D.involution.involution
local notation "G₁" => restrictedSimilitudeGroup D.basis D.involution.involution L
variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)

local notation "j₀" => AffineWeil.unit k L G₀
local notation "τ₀" => unitGaloisAut k L G₀ D.generator
variable
  (α : F ≃+* FiniteCompletion k D.v₀) (β : E.base.M ≃+* LocalCenter k M D.v₀)
  (e : E.extension.L ≃+* (FiniteCompletion k D.v₀ ⊗[k] L))
  (hα : Continuous α) (hα' : Continuous α.symm)
  (hβ : ∀ x : F, β (E.base.scalar x) =
    algebraMap (FiniteCompletion k D.v₀) (LocalCenter k M D.v₀) (α x))
  (hconj : ∀ z, β (E.base.unitary.coefficientConjugation z) =
    localConjugation k M D.v₀ (β z))
  (he : ∀ x : F, e (algebraMap F E.extension.L x) =
    algebraMap (FiniteCompletion k D.v₀) (FiniteCompletion k D.v₀ ⊗[k] L) (α x))
variable [NeZero n] (hact : ∀ s : E.extension.L, e (E.generator s) =
  (AlgHom.restrictScalars k (AlgEquiv.toAlgHom (realizedUpperScalarAction D))) (e s))

local notation "R" => similitudeRealizedLocalComparison D E α β e hα hα' hβ hconj he hact

open Langlands.HarmonicAnalysis (SchwartzBruhat)
attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

local notation "loc₁(" y ")" => atPlace k G₁ (.inr D.v₀) (rational k G₁ y)

open Filter SimilitudeRegularFibreMeasures

/-- Isolating tests for a prescribed pair in the chosen coordinates, with their
actual trace expansions and integrated trace identity. -/
structure SimilitudeIsolatedTracePair (Q : SimilitudeRealizedLocalComparison D E)
    (g : RationalGroupPoints k G₀) (f : SchwartzBruhat E.base.G) (φ : SchwartzBruhat E.upper.G) where
  tests : SimilitudeIsolatingTests D g
  baseMeasure : Q.baseHaar = tests.U.localMeasure D.v₀
  upperMeasure : Q.upperHaar = tests.W.localMeasure D.v₀
  baseTest : tests.f.atFinite D.v₀ ∘ Q.base = ⇑f
  upperTest : tests.φ.atFinite D.v₀ ∘ Q.upper = ⇑φ
  traceInputs : SimilitudeGlobalTraceInputs D tests.d tests.d' tests.σ tests.f.global tests.φ.global
  identity : SimilitudeTracePairIdentity D tests.d tests.d' tests.σ tests.f.global tests.φ.global

/-- The matching locus contains each regular local norm of the rational upper
point for which the isolating trace pair is available. -/
theorem mem_matchingLocus_of_isolatedTracePair
    (hGeom : SimilitudeStableBaseChangeGeometricComparison D)
    (g : RationalGroupPoints k G₀) (δ : RationalGroupPoints k G₁)
    (hg : IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G₀ g))
    (hδ : IsSimilitudeAdelicNormClass j₀ τ₀ l g (rationalNormOne k G₁ δ))
    (x : E.base.G) (hx : E.base.IsRegularSemisimple x) (hn : E.IsNormOf x ((R).upper.symm loc₁(δ)))
    (f : SchwartzBruhat E.base.G) (φ : SchwartzBruhat E.upper.G)
    (A : SimilitudeIsolatedTracePair D E R g f φ) : x ∈ matchingLocus (D := E) f φ := by
  let t := A.tests.finiteMatch
  obtain ⟨r, r', heq⟩ := SimilitudeIsolatingTests.prescribed_sums_eq D hGeom g hg
    (rationalNormOne k G₁ δ) hδ A.tests A.traceInputs A.identity
  obtain ⟨a, o, _, hF, hL⟩ := realized_rational_fibreSums D E α β e hα hα' hβ hconj he hact
    g δ hg hδ x hx hn (t.baseMeasures D.v₀) (t.twistedMeasures D.v₀) r r'
    ((R).baseHaar_preserving.map_eq.trans A.baseMeasure)
    ((R).upperHaar_preserving.map_eq.trans A.upperMeasure) f φ
    (A.tests.f.atFinite D.v₀) (A.tests.φ.atFinite D.v₀) A.baseTest A.upperTest (t.matching D.v₀)
  exact ⟨hx, a, o, hF.symm.trans (heq.trans hL)⟩

private local instance : T2Space F := (LocalFieldData.ofInstances F).fieldT2

/-- Rational approximation and regular local constancy give the elliptic identity
from isolating trace pairs at the approximating parameters. -/
theorem similitudeEllipticNormMatching_of_isolatedTracePairs
    (hClasses : UnramifiedSimilitudeRegularClassDescription E)
    (hBumps : SimilitudeStabilizingBumps D) (hCount : SimilitudeAdelicNormFibreCount D)
    (hGeom : SimilitudeStableBaseChangeGeometricComparison D)
    (hPairs : ∀ (f : SchwartzBruhat E.base.G) (φ : SchwartzBruhat E.upper.G), IsNormPair E f φ →
      ∀ (g : RationalGroupPoints k G₀) (δ : RationalGroupPoints k G₁),
        IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G₀ g) →
        IsSimilitudeStableNorm (k := k) (F := k) j₀ τ₀ l g δ →
        IsSimilitudeAdelicNormClass j₀ τ₀ l g (rationalNormOne k G₁ δ) →
        Nonempty (SimilitudeIsolatedTracePair D E R g f φ)) :
    SimilitudeEllipticNormMatching E := by
  intro f φ hpair x hx _ hz
  obtain ⟨z, hz⟩ := hz
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨rF⟩, ⟨rL⟩⟩ := hClasses x hx
  let : LocallyCompactSpace (E.base.centralizer x) :=
    (E.base.isClosed_centralizer x).locallyCompactSpace
  let a : SimilitudeRegularFibreChoices E x :=
    { ordinary := rF
      twisted := rL
      reference := Measure.haar
      referenceHaar := inferInstance
      ordinaryFrame y := ⟨y.property.2.choose, y.property.2.choose_spec⟩
      twistedFrame y := ⟨y.property.2.choose, y.property.2.choose_spec⟩ }
  obtain ⟨o⟩ := (similitudeRegularFibreNormalization E x hx).1 a
  refine ⟨a, o, o.matching_of_frequently f φ (frequently_iff.mpr ?_)⟩
  intro V hV
  obtain ⟨U, hU, hnU, hw⟩ := exists_stabilizingWindow D hBumps
  obtain ⟨δ, g, y, hy, hyr, hyn, _, hg, hgn, hδ⟩ := exists_rationalNormParameter_near D R hCount
    hx hz hV hU hnU (fun _ hu => hw hu)
  obtain ⟨A⟩ := hPairs f φ hpair g δ hg hgn hδ
  exact ⟨y, hy, mem_matchingLocus_of_isolatedTracePair D E α β e hα hα' hβ hconj he hact
    hGeom g δ hg hδ y hyr hyn f φ A⟩

end Langlands.BaseChange.Unitary
