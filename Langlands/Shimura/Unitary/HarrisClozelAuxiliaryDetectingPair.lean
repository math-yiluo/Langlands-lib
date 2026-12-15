import Langlands.Shimura.Unitary.HarrisClozelSplitDetectingPair
import Langlands.Shimura.Unitary.HarrisClozelAuxiliaryRegularPlace
import Langlands.Shimura.Unitary.HarrisClozelSplitStandard

/-! # Detection with regular support at the auxiliary split place -/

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
variable {E F A : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [FiniteDimensional E A]
  [IsTotallyReal E] [IsTotallyComplex F] [Algebra.IsQuadraticExtension E F]
  {r : ℕ} {D : CentralSimpleUnitaryData E F A (r + 1)}
open Langlands.Global.AdelicFunctoriality FiniteUnitary KottwitzLocal
open scoped Classical PlaceFactor
attribute [local instance] placeGroupPoints_totallyDisconnectedSpace

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Ge" => divisionGroup (E := E) (A := A)
open Langlands.JacquetLanglands ClozelPadicPlace Langlands.QuotientIntegration AlgebraInvolution
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension
attribute [local instance] subgroupBorelSpace'

variable [Algebra.IsCentral F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)] [IsCMField F]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (R : RealBaseAction D H)

open Langlands.Automorphic Langlands.Automorphic.Unramified.WeakInduction
open Langlands.Unramified Langlands.Correspondence

variable [CompactSpace (AdeleQuotient F)] {S : CuspidalOperatorRealization F r}
  {P : CuspidalSpectralPresentation.{0, 0} S} [CompleteSpace H]

namespace AuxiliaryRegularPlace
variable (a : AuxiliaryRegularPlace D P) (w : FinitePlacesAbove F a.v.1)

/-- The selected entries suffice for regular support regardless of the other components. -/
def RegularAt (c : DetectingPair R a.v.1) : Prop :=
  letI : w.1.asIdeal.LiesOver a.v.1.asIdeal := w.2
  ∀ (φ : ∀ p : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr p) → ℂ)
    (f : ∀ u : Global.FinitePlace E, (D.involution.baseChange (u.adicCompletion E)).unitary → ℂ),
    (∀ p : FinitePlacesAbove F a.v.1, φ p.1 = c.φ p.1) → f a.v.1 = c.f →
    HasSplitRegularSupport D a.q a.v w.1 a.split (a.chart w) φ f

attribute [local instance] localSphericalRationalAddCommGroup localSphericalContinuousAddCommGroup
  localSphericalSmoothAddCommGroup localSphericalFormsAddCommGroup localSphericalSpaceAddCommGroup
  heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

/-- The split local transfer in the auxiliary chart supplies a detecting pair with
regular support on both sides. -/
theorem exists_regularAt (hi : (P.localComponent w.1).IsIrreducible)
    (ha : (P.localComponent w.1).IsAdmissible) {Y : ModuleCat ℂ}
    {τ : Representation ℂ (PlaceGroupPoints F Gd (.inr w.1)) Y}
    (ho : R.OccursAt w.1 τ)
    (hj : IsSplitLocalTransfer (A := A) w.1 (ModuleCat.of ℂ (P.localComponent w.1).Space)
      (P.localComponent w.1).representation Y τ) :
    ∃ c : DetectingPair R a.v.1, a.RegularAt R w c := by
  have : w.1.asIdeal.LiesOver a.v.1.asIdeal := w.2
  let G := GeneralLinear (r + 1) (CompletionPadic.padicField w.1).Carrier
  let _ : TopologicalSpace G := (CompletionPadic.padicField w.1).canonicalGeneralLinearTopology (r + 1)
  let _ : IsTopologicalGroup G :=
    (CompletionPadic.padicField w.1).canonicalGeneralLinearTopologicalGroup (r + 1)
  let _ : MeasurableSpace G := borel _
  let _ : BorelSpace G := ⟨rfl⟩
  let e := splitMatrixPadicChart w.1 (a.chart w)
  have : T2Space G := e.symm.toHomeomorph.isEmbedding.t2Space
  have : SecondCountableTopology G := e.symm.toHomeomorph.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace G := e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : TotallyDisconnectedSpace G :=
    ⟨isTotallyDisconnected_of_image e.symm.continuous.continuousOn e.symm.injective
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  let ρ := (P.localComponent w.1).representation
  have ho' : R.OccursAt w.1 (ρ.comp e.toMulEquiv.toMonoidHom) := by
    obtain ⟨j, hj0, hj'⟩ := ho
    obtain ⟨u⟩ := IsSplitLocalTransfer.equiv (a.chart w) hj
    refine ⟨j.comp u.toLinearEquiv.toLinearMap, ?_, ?_⟩
    · intro hz
      apply hj0
      ext y
      obtain ⟨x, rfl⟩ := u.toLinearEquiv.surjective y
      exact LinearMap.congr_fun hz x
    · intro g x
      exact (congrArg j (LinearMap.congr_fun (u.toIntertwiningMap.isIntertwining' g) x)).trans
        (hj' g (u.toLinearEquiv x))
  obtain ⟨test⟩ := a.nonempty_tests w hi ha
  let m := sphericalHaar (CompletionPadic.padicField w.1) r
  have : m.IsHaarMeasure := sphericalHaar_isHaar _ _
  have hρ := (P.localComponent w.1).isAdmissible_canonical_iff.mpr ha
  refine ⟨R.splitDetectingPair a.v.1 w.1 a.split e hρ hi ho' m test.factors test.character_ne_zero, ?_⟩
  intro φ f hφ hf
  exact hasSplitRegularSupport_of_matrixTests D a.q a.v w.1 a.split (a.chart w) ρ hρ test φ f hφ hf

end AuxiliaryRegularPlace
end Langlands.Shimura.HarrisClozel
