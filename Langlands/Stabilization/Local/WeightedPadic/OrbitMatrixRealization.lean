import Langlands.Stabilization.Local.WeightedPadic.OrbitMatrix
import Langlands.Stabilization.Local.WeightedPadic.OrbitSectionPairing
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionGluing
import Langlands.Representation.Plancherel.NormalizedProductCompactTensor

/-! # Compact basis entries on an ordinary orbit of inducing data -/
noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Topology TensorProduct

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
open HarishChandraSchwartz HarishChandraSchwartz.RationalSemistandard
open HarishChandraSchwartz.RationalSourceFourierData Plancherel
attribute [local instance] dim_nonempty centerTorus_affine centerNormal rangeNormal
  quotientMeasurable quotientBorel quotientHaar_haar quotientHaar_inv
  rationalInducedNonarchimedean rationalInducedSecondCountable

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (X : SourceSpace F)
  (s : RationalSourceFourierData.{0,0} X.G)
  (t : RationalSemistandardTheta.{0,0} s.centerInclusion s.splitComponent s.quotientHaar)

namespace OrbitBasis

set_option hygiene false in
local notation "mdl" => chosenLeviModel t.1
set_option hygiene false in
local notation "cdat" => s.compactData t.1
set_option hygiene false in
local notation "rep" => orbitRepresentative mdl (s.centerInclusion t.1) (s.splitComponent t.1)
  (s.quotientHaar t.1) t.2
set_option hygiene false in
local notation "sq" => orbitRepresentative_isSquareIntegrable mdl (s.centerInclusion t.1)
  (s.splitComponent t.1) (s.quotientHaar t.1) t.2
set_option hygiene false in
local notation "cen" => (mdl).splitCenter (s.centerInclusion t.1)
set_option hygiene false in
local notation "hcen" => (mdl).splitCenter_le_center (s.centerInclusion t.1) (s.splitComponent t.1)

/-- The unitary character cover in the chosen Levi coordinates. -/
abbrev Parameter := Fin (rationalImageRank (mdl).scheme) → Circle

/-- The source character measure divided by the order of the self-twist group. -/
def measure : Measure (Parameter X s t) :=
  unitaryOrbitParameterMeasure rep cen hcen (s.quotientHaar t.1) sq (mdl).normCharacters
    (mdl).unitaryCoordinates.toMulEquiv
    (SourceMeasure.unitaryCharacterHaar mdl (s.centerInclusion t.1) (s.splitComponent t.1)
      (s.finiteIndex t.1))

/-- The pullback of the component density, before the outer Levi sum. -/
def density (z : Parameter X s t) : ℂ :=
  GlobalForm.componentDensity s.reductive s.centerInclusion s.splitComponent s.quotientHaar
    s.comparison.presentation s.packets t
    (discreteSeriesOrbitMap cen hcen (s.quotientHaar t.1) (mdl).normCharacters
      (discreteSeriesClass cen hcen (s.quotientHaar t.1) rep sq)
      ((mdl).unitaryCoordinates.symm z))

abbrev Vector := CompactInductionPicture (decomposition t.1) (cdat).compact (rep).obj
abbrev Covector := CompactInductionPicture (decomposition t.1) (cdat).compact (rep).obj.contragredient
abbrev Picture := ProductInducedCompactPicture (decomposition t.1) (cdat).compact (rep).obj

/-- Independent algebraic bases for the two compact inductions. -/
structure Bases where
  I : Type
  J : Type
  left : Module.Basis I ℂ (Vector X s t)
  right : Module.Basis J ℂ (Covector X s t)

/-- A pure tensor basis, transported by the parameter-independent compact chart. -/
def basis (b : Bases X s t) : Module.Basis (b.I × b.J) ℂ (Picture X s t) :=
  have := (isClosed_parabolic t.1).locallyCompactSpace
  (b.left.tensorProduct b.right).map
    (normalizedCompactProductChart (mdl).normCharacters (decomposition t.1) (cdat).compact
      (isClosed_radical t.1) (isClosed_parabolic t.1) (cdat).isCompact (cdat).factorization
      (mdl).continuous_normCharacters (cdat).projection_continuous (rep).obj 1)

private def restrictToComap {U V : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (L : U →ₗ[ℂ] V) (S : Submodule ℂ U) (T : Submodule ℂ V) :
    ↥(S ⊓ T.comap L) →ₗ[ℂ] T :=
  (L.comp (S ⊓ T.comap L).subtype).codRestrict T fun u => u.property.2

/-- Compact restriction of a coherent smooth section, with its finite smooth range. -/
def compactSection : OrbitSection.Space (X := X) s t →ₗ[ℂ]
    finiteSmoothFamilies (Fin (rationalImageRank (mdl).scheme)) (Picture X s t) :=
  restrictToComap (WeylSections.orbitCompactRestriction mdl cdat rep)
    (coherentProductInducedOrbitSections (mdl).normCharacters rep
      (decomposition t.1) (isClosed_radical t.1)) (finiteSmoothFamilies _ _)

/-- Compact restriction of the actual transform. -/
def restriction : SchwartzBruhat (rationalPoints X.G) →ₗ[ℂ]
    finiteSmoothFamilies (Fin (rationalImageRank (mdl).scheme)) (Picture X s t) :=
  (compactSection X s t).comp (OrbitSection.transform (X := X) s t)

/-- Coordinates of a finite smooth family as one finitely supported vector of functions. -/
def coordinates {J V I : Type} [Fintype J] [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis I ℂ V) :
    finiteSmoothFamilies J V →ₗ[ℂ] I →₀ ((J → Circle) → ℂ) :=
  let includeFun : smoothFiniteTorusFunctions J →ₗ[ℂ] ((J → Circle) → ℂ) :=
    (smoothFiniteTorusFunctions J).toSubmodule.subtype
  (Finsupp.mapRange.linearMap includeFun).comp
    ((TensorProduct.equivFinsuppOfBasisRight b).toLinearMap.comp
      (smoothTensorFamilyEquiv J V).symm.toLinearMap)

/-- The same linear test map is used in both slots. -/
def slot (b : Bases X s t) : SchwartzBruhat (rationalPoints X.G) →ₗ[ℂ]
    (b.I × b.J) →₀ (Parameter X s t → ℂ) :=
  (coordinates (basis X s t b)).comp (restriction X s t)

/-- The inverse-degree form on the normalized induction, evaluated on two
compact vectors after translating the first by the twisted diagonal. -/
def coefficient (v w : Picture X s t) (g : rationalPoints X.G) (z : Parameter X s t) : ℂ :=
  let A := unitaryOrbitParameterRepresentative (mdl).normCharacters rep
    (mdl).unitaryCoordinates.toMulEquiv z
  let E := WeylSections.parameterFiberCompactEquiv mdl cdat rep z
  let B := SourceForm.representativeForm s.reductive mdl (s.comparison.presentation t.1)
    cdat rep cen hcen (s.quotientHaar t.1) sq A
  B.inner ((WeylSections.orbitFiber A.val).representation
    (rationalPoints.mapEquiv X.α g, g) (E.symm v)) (E.symm w)

/-- Haar scale, twist and conjugated density-weighted coefficient of the specified vectors. -/
def kernel (b : Bases X s t) (i j : b.I × b.J) (q : rationalPoints X.G ⧸ fixedCenter X)
    (z : Parameter X s t) : ℂ :=
  let dg := Plancherel.RationalDynamicSource.ambientHaar s.compact s.compact_isCompact
  (Measure.haarScalarFactor X.D.dg dg : ℂ) * ((X.D.ω q.out : ℂ) *
    star (density X s t z * coefficient X s t (basis X s t b i) (basis X s t b j) q.out z))

end OrbitBasis

open OrbitBasis

/-- The compact bases and analytic properties of the resulting individual entries. -/
structure OrbitMatrixData where
  bases : Bases X s t
  integrable : ∀ h f i j q, Integrable
    (fun z => slot X s t bases h i z * star (slot X s t bases f j z) *
      kernel X s t bases i j q z) (measure X s t)
  continuous : ∀ h f i j, Continuous (fun q =>
    ∫ z, slot X s t bases h i z * star (slot X s t bases f j z) *
      kernel X s t bases i j q z ∂measure X s t)

variable {X s t}

/-- The two coordinates use the identical basis, cover, and measure. -/
def OrbitMatrixData.matrix (D : OrbitMatrixData X s t) : OrbitMatrix X where
  Ω := Parameter X s t
  dm := measure X s t
  I := D.bases.I × D.bases.J
  J := D.bases.I × D.bases.J
  A := slot X s t D.bases
  B := slot X s t D.bases
  kernel := kernel X s t D.bases
  integrable := D.integrable
  continuous := D.continuous

/-- Realize the two matrix slots of one orbital character before truncation. -/
def OrbitMatrixRealization : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X : SourceSpace F),
    AdmissibleCharacter X → ∀ (s : RationalSourceFourierData.{0,0} X.G)
      (t : RationalSemistandardTheta.{0,0} s.centerInclusion s.splitComponent s.quotientHaar),
      ∃ D : OrbitMatrixData X s t, ∀ h f : SchwartzBruhat (rationalPoints X.G),
        (s.fourierFamily (rationalSchwartzOfTestFunction s.compact.isOpen
          s.compact_isCompact s.iwasawa s.embedding h) t = 0 → D.matrix.A h = 0) ∧
        ∀ q : rationalPoints X.G ⧸ fixedCenter X, (∫ y, star (f y) *
          ((X.D.ω q.out : ℂ) * orbitCharacter X s t h ((rationalTwist X.α).conj q.out y)) ∂X.D.dg) =
          ∑ i ∈ (D.matrix.A h).support, ∑ j ∈ (D.matrix.B f).support, D.matrix.entry h f i j q

#check OrbitMatrixData
#check OrbitMatrixData.matrix
#check OrbitMatrixRealization

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
