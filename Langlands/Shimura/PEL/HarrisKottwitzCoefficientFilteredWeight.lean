import Langlands.Shimura.PEL.HarrisKottwitzCoefficientTateAction
import Langlands.Shimura.PEL.HarrisKottwitzCoefficientFrameMultiplier
import Langlands.Shimura.Coefficients.TateFrameFieldComparison

/-! # Harris stalk weights from a filtered Tate comparison -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct Padic

noncomputable section

namespace Langlands.AbelianScheme.Tate

/-- A positive power acts on the kernel of an inertia difference with
semiabelian weights, with toric subspace equal to the image of the difference. -/
def HasFilteredTateComparison {M V : Type} [Field M] [Algebra M ℂ]
    [AddCommGroup V] [Module M V] (T H : Module.End M V) (Q : ℕ) : Prop :=
  ∃ (Y D : Type) (_ : AddCommGroup Y) (_ : Module M Y) (_ : AddCommGroup D) (_ : Module M D)
    (d : ℕ) (U : Module.End M Y) (e : Y →ₗ[M] V) (i : D →ₗ[M] Y), 0 < d ∧
      Langlands.LinearAlgebra.HasSquareZeroFiltration (T ^ d) (H - 1) U e i ∧
      HasSemiabelianWeights (Q ^ d) (U.baseChange ℂ) (i.baseChange ℂ)

end Langlands.AbelianScheme.Tate

set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open Langlands.AlgebraicGeometry
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.LinearAlgebra Module.End
open EtaleDerivedSections EtaleInverseImage EtaleFrobeniusCorrespondenceLefschetz

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)
  (U : SmallCMLevel D) [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

local notation "chosen" => chosenCMLevelRepresentation D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q
local notation "B" => ((chosen) U).base
local notation "m" => harrisCoefficientPrime p
local notation "hm" => harrisCoefficientPrime_ne_zero p
local notation "system" => cmHarrisCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p m hm
  existence geometry hRigid
local notation "Rcoeff" => HarrisCoefficientIntegers K p

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]
  {β : Spec (.of Ω) ⟶ Spec (.of F)}
  (s : Spec (.of Ω) ⟶ (B).obj.left) (hs : s ≫ (B).obj.hom = β)
  (σ : Spec (.of Ω) ≅ Spec (.of Ω)) (hσ : σ.hom ≫ s = s)

local notation "cΩ" => _root_.ConnectedComponents.mk (Classical.arbitrary (Spec (.of Ω)))
local notation "c" => componentMap s cΩ
local notation "X" => componentCMBase D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality B c
local notation "f" => cmHarrisPointComponentMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality s hs
local notation "FieldBase" => cmConnectedFieldTest D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality β
local notation "jf" => (HarrisGeometricPoint.identity Ω).comp (f).hom.left
local notation "admissible" Y:max => componentwiseAdmissibleCMBase_of_relativeDual D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality existence geometry Y
local notation "b" => cmHarrisComponentInclusion D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality B c (admissible (X).obj)
local notation "repr" => cmHarrisFramedRepresentative D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor chosen U (admissible (X).obj) jf b
local notation "hf" => cmHarrisPointComponentMap_fixed D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality s hs σ.hom hσ
local notation "fixPoint" => (show σ.hom ≫ (jf).hom = (jf).hom from by
  change σ.hom ≫ (𝟙 _ ≫ (f).hom.left) = 𝟙 _ ≫ (f).hom.left
  simpa only [Category.id_comp] using (hf))
local notation "gamma" => pointPrecompositionAut (hs := (jf).finiteFibers) fixPoint
local notation "sectionsAt" => ((system) ⋙ inverseImage s Rcoeff) ⋙ sections (Spec (.of Ω)) Rcoeff

open Langlands.Global AdelicFunctoriality Langlands.AbelianScheme.Tate

variable (lam : FinitePlacesAbove K p)

local notation "Klam" => FiniteCompletion K lam.1
private local instance : Algebra Rcoeff Klam := harrisCoefficientComponentAlgebra K p lam
private local instance : lam.1.asIdeal.LiesOver p.asIdeal := lam.2
local notation "Bη" => (repr).1.1.actionObj.abelianScheme
local notation "coordinateEquiv" => localFrameToPrimeEquiv Bη h (repr).1.1.actionObj.action
  A (jf).hom p (repr).2.val.1
local notation "TateAction" => primeTateMonodromyAt (jf).hom (jf).finiteFibers htor
  (X).property.torsionUnits Bη p
local notation "coeffAction" => ρ.actVia (FiniteExtension.completionMap p lam.1).toRatAlgHom

local notation "ell" => (Rat.HeightOneSpectrum.primesEquiv p).val
local notation "T" => ((TateAction) gamma⁻¹).toLinearMap
local notation "P" => (limMap (pointSectionsPullback (system) s σ.hom hσ)).hom.baseChange Klam

private local instance : Algebra ℚ (FiniteCompletion ℚ p) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ p
private local instance : Algebra ℚ Klam :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 K) K lam.1

local notation "intertwiner" => cmHarrisCoefficientPointTateIntertwiner D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p existence geometry
  hRigid s hs σ hσ lam
local notation "exponent" => TateTwist.Geometry.HasTwistExponent (jf).hom (jf).finiteFibers ell

set_option maxHeartbeats 4200000 in
/-- The similitude used to intertwine coefficient pullback with the representation
has multiplier given by the inverse twist exponent. -/
theorem cmHarrisCoefficientPointTateIntertwiner_multiplier [CharZero Ω]
    {Q : ℕ} (he : (exponent) gamma⁻¹ Q) :
    letI := auxiliaryStarRing D C
    (AlgebraInvolution.Points.multiplier D.rationalInvolution (FiniteCompletion ℚ p)
      (intertwiner).1 : FiniteCompletion ℚ p) = Q := by
  let := auxiliaryStarRing D C
  let i := cmHarrisCoefficientPointIntertwiner D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid s hs σ hσ
    Klam
  let : CharZero (jf).Ω := inferInstanceAs (CharZero Ω)
  exact cmHarrisPrimeTateFrame_inv_multiplier (jf).hom (jf).finiteFibers htor
    (X).property.torsionUnits D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h (repr).1.1
    (hμfin := (X).property.muFinite) (hμet := (X).property.muEtale)
    p Q (repr).2.val gamma i.1 i.2.property.1 he

variable (τ : Spec (.of Ω) ≅ Spec (.of Ω)) (hτ : τ.hom ≫ s = s)
local notation "hfτ" => cmHarrisPointComponentMap_fixed D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality s hs τ.hom hτ
local notation "fixPointτ" => (show τ.hom ≫ (jf).hom = (jf).hom from by
  change τ.hom ≫ (𝟙 _ ≫ (f).hom.left) = 𝟙 _ ≫ (f).hom.left
  simpa only [Category.id_comp] using (hfτ))
local notation "gammaτ" => pointPrecompositionAut (hs := (jf).finiteFibers) fixPointτ
local notation "H" => ((TateAction) gammaτ⁻¹).toLinearMap
local notation "multiplier_eq" => cmHarrisCoefficientPointTateIntertwiner_multiplier D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q U ρ p existence
  geometry hRigid s hs

set_option maxHeartbeats 8500000 in
/-- The filtered Tate comparison at a fixed point gives Weil eigenvalues
for coefficient pullback when the inertia operator acts trivially on coefficients. -/
theorem cmHarrisCoefficientPoint_hasWeilEigenvalues_of_filtered [CharZero Ω]
    {w : ℤ} (hw : ρ.HasRationalScalarWeight w) {Q : ℕ} (hQ : 1 < Q)
    (he : (exponent) gamma⁻¹ Q) (heτ : (exponent) gammaτ⁻¹ 1)
    (htrivial : pointSectionsPullback (system) s τ.hom hτ = 𝟙 _)
    (hT : letI := auxiliaryStarRing D C
      ∀ [Algebra ℚ_[ell] ℂ], HasFilteredTateComparison (T) (H) Q)
    (ι : Klam →+* ℂ) :
    letI := ι.toAlgebra
    ∀ z : ℂ, HasEigenvalue ((P).baseChange ℂ) z →
      Cohomology.Weights.IsWeilNumber Q w z := by
  let : Algebra Klam ℂ := ι.toAlgebra
  let : Algebra K ℂ := (ι.comp (algebraMap K Klam)).toAlgebra
  let : IsScalarTower K Klam ℂ := IsScalarTower.of_algebraMap_eq' rfl
  let : IsSimpleRing A := D.simple
  let := auxiliaryStarRing D C
  let φ := (FiniteExtension.completionMap p lam.1).toRatAlgHom
  let : Algebra ℚ_[ell] ℂ := (ι.comp (φ.comp (primeFrameFieldEquiv p).symm.toAlgHom).toRingHom).toAlgebra
  obtain ⟨Y, Z, _, _, _, _, d, V, e, i, hd, hfilt, hweights⟩ := hT
  let j := (intertwiner)
  let bInertia := cmHarrisCoefficientPointKernelSimilitude D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p existence geometry hRigid s hs τ hτ lam htrivial
  have hmτ : AlgebraInvolution.Points.multiplier D.rationalInvolution (FiniteCompletion ℚ p)
      bInertia.val = 1 := by
    apply Units.ext
    exact ((multiplier_eq τ hτ lam heτ)).trans Nat.cast_one
  intro z hz
  have hz' := (hasEigenvalue_baseChange_iff ℂ j.2.val («f» := (P))
    (g := ((coeffAction) j.1).toLinearMap) (fun x => by
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe] using
        DFunLike.congr_fun j.2.property.1 x) z).mp hz
  exact AlgebraInvolution.AlgebraicRepresentation.isWeilNumber_of_filteredTateFrame_equiv
    (primeFrameFieldEquiv p) (coordinateEquiv)
    (localFrameToPrimeEquiv_smul Bη h (repr).1.1.actionObj.action A (jf).hom p (repr).2.val.1)
    ρ hw φ (fun _ => rfl) j.1 bInertia.val hQ hd (multiplier_eq σ hσ lam he) hmτ bInertia.val.property
    («T» := (T)) («H» := (H)) j.2.property.2 bInertia.property hfilt hweights z hz'

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
