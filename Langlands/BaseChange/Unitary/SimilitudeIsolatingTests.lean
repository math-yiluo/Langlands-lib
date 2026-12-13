import Langlands.BaseChange.Unitary.SimilitudeOutsideFactors

/-! # Isolating tensor tests and their prescribed sums -/

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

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
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "X" => normOneSubgroup k G
local notation "Y" => normOneSubgroup k H
local notation "θ₁" => ContinuousMulEquiv.refl X
local notation "θσ" => normOneAut k τ
open private similitudeRealCentralAverage from Langlands.BaseChange.Unitary.SimilitudeRationalClasses

private local instance (J : GroupScheme (Spec (CommRingCat.of k))) [IsAffine J.X.left] :
    MeasurableSpace (InfiniteAdelicGroupPoints k J) := borel _

private local instance (J : GroupScheme (Spec (CommRingCat.of k))) [IsAffine J.X.left] :
    BorelSpace (InfiniteAdelicGroupPoints k J) := ⟨rfl⟩

local notation "gAt[" v ", " g "]" => atPlace k G (.inr v) (rational k G g)
local notation "twistAt[" v "]" =>
  GroupScheme.affinePointsTarget H (τ).asIso.hom (placeCompletion k (.inr v))

/-- Auxiliary data to isolate one rational fibre with nonvanishing ordinary
outside factors. The prescribed place is exempt from the local equality. -/
structure SimilitudeIsolatingTests (g : RationalGroupPoints k G) where
  d : SimilitudeTraceNormalization k G iG
  d' : SimilitudeTraceNormalization k H iH
  σ : SimilitudeTwistNormalization k H iH τ
  diagonal : SimilitudeDiagonalHaarComparison D d d'
  S : Finset (Langlands.Global.FinitePlace k)
  U : SimilitudeTensorLevel k G S
  W : SimilitudeTensorLevel k H S
  f : SimilitudeTensorTest k G U
  φ : SimilitudeTensorTest k H W
  finiteMatch : SimilitudeGlobalFiniteMatch D f φ true
  charts : SimilitudeGlobalArchimedeanCharts D
  archMatch : SimilitudeArchimedeanMatch D charts f φ
  ordinarySupport : ∀ x : rationalNormOneSubgroup k G,
    (∃ h : X, similitudeCentralAverage k G iG d f.global (twistedConj θ₁ h x.val) ≠ 0) →
      IsSimilitudeAdelicStableClass (k := k) g x.val
  twistedSupport : ∀ z : rationalNormOneSubgroup k H,
    (∃ h : Y, similitudeCentralAverage k H iH d' φ.global (twistedConj θσ h z.val) ≠ 0) →
      IsSimilitudeAdelicNormClass j τ l g z.val
  realNonzero : ∀ m : SimilitudeLocalOrbitalMeasures (MonoidHom.id _) U.infiniteMeasure,
    m.value (similitudeRealCentralAverage G iG f.arch) (infinite k G (rational k G g)) ≠ 0
  finiteNonzero : ∀ v, v ≠ D.v₀ → ∀ r,
    similitudeFiniteStableFactor D f g v (finiteMatch.baseMeasures v) r ≠ 0

/-- The trace identity for isolating tests implies equality of the prescribed
orbital sums in scheme coordinates for a choice of representatives. -/
theorem SimilitudeIsolatingTests.prescribed_sums_eq
    (hGeom : SimilitudeStableBaseChangeGeometricComparison D)
    (g : RationalGroupPoints k G) (hg : IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g))
    (y : Y) (hy : IsSimilitudeAdelicNormClass j τ l g y) (A : SimilitudeIsolatingTests D g)
    (hTrace : SimilitudeGlobalTraceInputs D A.d A.d' A.σ A.f.global A.φ.global)
    (hIdentity : SimilitudeTracePairIdentity D A.d A.d' A.σ A.f.global A.φ.global) :
    ∃ (r : SimilitudeFibreRepresentatives (MonoidHom.id _) (SimilitudeStablyConjugate gAt[D.v₀, g]))
      (r' : SimilitudeFibreRepresentatives twistAt[D.v₀] (IsSimilitudeStableNorm j τ l gAt[D.v₀, g])),
      (∑ i, (A.finiteMatch.baseMeasures D.v₀).value (A.f.atFinite D.v₀) (r.point i)) =
        ∑ i, (A.finiteMatch.twistedMeasures D.v₀).value (A.φ.atFinite D.v₀) (r'.point i) := by
  obtain ⟨_, _, h, hfac⟩ := exists_prescribedFactorization_of_isolated_trace D A.d A.d' A.σ
    A.finiteMatch A.charts A.diagonal A.archMatch hGeom hTrace hIdentity g hg y hy
    A.ordinarySupport A.twistedSupport
  exact exists_prescribed_sums_eq_of_factorization D A.finiteMatch g y h hfac
    A.realNonzero A.finiteNonzero

end

end Langlands.BaseChange.Unitary
