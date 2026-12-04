import Langlands.Automorphic.CuspidalRealizationClosureCuspidal
import Langlands.Automorphic.RealizationSummandCompletion
import Langlands.Global.GeneralLinearLocalInclusionComparison

/-! # Cuspidal form classes and the band completion in canonical quotient `L²` -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2600

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open GroupSchemeFunctions OperatorDeterminantSlice

local instance canonicalCompletionAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance canonicalCompletionSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)

local notation "n" => (r + 1)
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "hGL" => isConnectedReductive_generalLinear F (Fin n)
local notation "L" => Lp ℂ 2 (canonicalMeasure F GLG)
local notation "π" => canonicalL2RightAction F GLG centralSplitTorusCharacter hGL
local notation "eGL" => GeneralLinearGroupPoints.adelicHomeomorph F n

local instance canonicalCompletionRationalAddCommGroup :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance canonicalCompletionContinuousAddCommGroup :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance canonicalCompletionFiniteSmoothAddCommGroup :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance canonicalCompletionAutomorphicAddCommGroup :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
local instance canonicalCompletionStableAddCommGroup :
    AddCommGroup (StableAutomorphicFunctions F n) := Submodule.addCommGroup _
local instance canonicalCompletionRealizationAddCommGroup (R : OperatorRealization F n) :
    AddCommGroup R.Space := Submodule.addCommGroup _

local notation "T₀" => canonicalTorus F GLG
local notation "i₀" => canonicalComponent F GLG
local notation "L₀" => Lp ℂ 2 (positiveRationalQuotientHaarMeasure F GLG T₀ i₀)

variable (R : CuspidalOperatorRealization F r)

set_option maxHeartbeats 180000 in
private theorem realizationClosure_eq_closure_range (φ : R.Space →ₗ[ℂ] L)
    (hφ : ∀ f : R.Space,
      IsCanonicalGeneralLinearFormClass F r (φ f) (R.realization.toContinuous f)) :
    (LinearMap.range φ).topologicalClosure = cuspidalRealizationClosure F r R := by
  have hset : {z | ∃ f : R.Space,
      IsCanonicalGeneralLinearFormClass F r z (R.realization.toContinuous f)} =
      (LinearMap.range φ : Set L) := by
    ext z
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨f, (canonicalL2Equiv F GLG).symm.injective ?_⟩
      exact GeneralLinearCuspidalMultiplicityOne.isGeneralLinearFormClass_unique F r T₀ i₀
        (hφ f) hf
    · rintro ⟨f, rfl⟩
      exact ⟨f, hφ f⟩
  unfold cuspidalRealizationClosure
  rw [hset, Submodule.span_eq]

omit [CompactSpace (AdeleQuotient F)] in
set_option maxHeartbeats 180000 in
private theorem adelicSymm_ofFinite_inclusion (p : Langlands.Global.FinitePlace F)
    (g : FiniteLocalGL F n p) :
    (eGL).symm (AdelicGL.ofFinite F n (FiniteAdelicGL.localInclusion F n p g)) =
      ofPlace F GLG (.inr p)
        ((GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of F)
          (placeCompletion F (.inr p))).symm g) := by
  let m := GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of F)
    (placeCompletion F (.inr p))
  let y := m.symm g
  have hy : Langlands.TraceFormula.localGLHomeomorph F n (.inr p) y = g :=
    m.apply_symm_apply g
  apply (eGL).injective
  change _ = (eGL) (ofPlace F GLG (.inr p) y)
  rw [ContinuousMulEquiv.apply_symm_apply,
    GeneralLinearGroupPoints.adelicHomeomorph_ofPlace F n p y, hy]

variable (χ : IdeleClassGroup (𝓞 F) F →ₜ* ℂˣ)
  (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1) (hRχ : R.realization.HasCentralCharacter χ)
  (b : R.realization.UnitaryForm) (hb : ComputesBandInnerProduct R.realization b)

set_option maxHeartbeats 200000 in
/-- A finite-place equivariant injection of the cuspidal realization into canonical quotient
`L²`, together with an adelic isometric identification of the band completion with the
closure of the form classes. -/
def HasCanonicalRealizationCompletion : Prop :=
  ∃ φ : R.Space →ₗ[ℂ] L, Function.Injective φ ∧
    (LinearMap.range φ).topologicalClosure = cuspidalRealizationClosure F r R ∧
    (∀ p (g : FiniteLocalGL F n p) f,
      φ (R.realization.localRepresentation p g f) = canonicalL2LocalAction F r p g (φ f)) ∧
    ∃ J : b.HilbertCompletion →ₗᵢ[ℂ] L,
      Set.range J = (cuspidalRealizationClosure F r R : Set L) ∧
      ∀ (a : AdelicGL F n) (x : b.HilbertCompletion),
        J ((adelicCompletion R χ hχ hRχ b hb).action a x) = π ((eGL).symm a) (J x)

section SplitComponent

omit [CompactSpace (AdeleQuotient F)] in
private def toCanonical (W : Submodule ℂ L₀) : W →ₗᵢ[ℂ] L :=
  (canonicalL2Equiv F GLG).toLinearIsometry.comp W.subtypeₗᵢ

local instance canonicalCompletionFiniteIndex :
    (characterRestrict (i₀)).range.FiniteIndex :=
  canonical_finiteIndex F GLG hGL

local instance canonicalCompletionNormOneHaar :
    (Measure.haar : Measure (normOneSubgroup F GLG)).IsMulRightInvariant :=
  AdelicGroupPoints.normOneHaarRightInvariant F GLG (hGL).smooth (hGL).connectedSpace

variable (hPD : ParabolicDynamicStatement.{0})
  (hi : Function.Injective (characterRestrict (canonicalComponent F
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)))))
  (I : Type) [Fintype I]
  (e : (canonicalTorus F (GroupScheme.GeneralLinear.groupScheme
    (Fin (r + 1)) (CommRingCat.of F))).toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
  (hc : IsCentral (canonicalComponent F
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))))

local notation "C" => fullAEL2CuspidalSubmodule F GLG hPD hGL T₀ i₀ hi I e hc
local notation "πc" => fullAEL2CuspidalBoundedRightAction F GLG hPD hGL T₀ i₀ hi I e hc

local notation "E" => toCanonical F r C

set_option maxHeartbeats 350000

omit [CompactSpace (AdeleQuotient F)] in
private theorem toCanonical_intertwines (pd : ParabolicDynamicStatement.{0})
    (hinj : Function.Injective (characterRestrict (i₀)))
    (K : Type) [Fintype K] (splitEquiv : (T₀).toGrp ≅ splitTorus (Spec (CommRingCat.of F)) K)
    (central : IsCentral (i₀)) (a : AdelicGroupPoints F GLG)
    (x : fullAEL2CuspidalSubmodule F GLG pd hGL T₀ i₀ hinj K splitEquiv central) :
    (canonicalL2Equiv F GLG)
        (fullAEL2CuspidalBoundedRightAction F GLG pd hGL T₀ i₀ hinj K splitEquiv central a x).val =
      π a ((canonicalL2Equiv F GLG) x.val) := by
  let hInv := haarQuotientMeasureRightInvariant F GLG T₀ i₀ hinj K splitEquiv central
  change canonicalL2Equiv F GLG (quotientL2RightAction F GLG T₀ i₀ _ hInv a x.val) =
    π a (canonicalL2Equiv F GLG x.val)
  exact canonicalL2Equiv_rightAction F GLG centralSplitTorusCharacter hGL hInv a x.val

variable (hdesc : RealizationSummand.HasPositiveDescent F r
  (canonicalTorus F (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)))
  (canonicalComponent F (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)))
  R)

local notation "Φ" => RealizationSummand.classMap F r T₀ i₀ R hdesc hi I e hc hPD
local notation "Φcan" => LinearMap.comp (LinearIsometry.toLinearMap (E)) Φ

omit [CompactSpace (AdeleQuotient F)] in
private theorem canonicalClass_isFormClass (x : L₀) (f : ContinuousRationalFunctions F n)
    (hx : IsGeneralLinearFormClass F r T₀ i₀ x f) :
    IsCanonicalGeneralLinearFormClass F r ((canonicalL2Equiv F GLG) x) f := by
  change IsGeneralLinearFormClass F r T₀ i₀
    ((canonicalL2Equiv F GLG).symm ((canonicalL2Equiv F GLG) x)) f
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact hx

include hPD hi I e hc hdesc in
private theorem canonicalClassMap_isFormClass (f : R.Space) :
    IsCanonicalGeneralLinearFormClass F r (Φcan f) (R.realization.toContinuous f) :=
  canonicalClass_isFormClass F r (Φ f).val (R.realization.toContinuous f)
    (RealizationSummand.isGeneralLinearFormClass_classMap F r T₀ i₀ R hdesc hi I e hc hPD f)

include hPD hi I e hc hdesc

private theorem canonicalClass_local (p : Langlands.Global.FinitePlace F)
    (g : FiniteLocalGL F n p) (f : R.Space) :
    Φcan (R.realization.localRepresentation p g f) = canonicalL2LocalAction F r p g (Φcan f) := by
  let d := FiniteAdelicGL.localInclusion F n p g
  let a := (eGL).symm (AdelicGL.ofFinite F n d)
  have ht : E (Φ (R.realization.finiteRepresentation d f)) = E (πc a (Φ f)) :=
    congrArg (⇑(E)) (RealizationSummand.classMap_finite F r T₀ i₀ R hdesc hi I e hc hPD d f)
  refine ht.trans ((toCanonical_intertwines F r hPD hi I e hc a (Φ f)).trans ?_)
  exact congrArg (fun b => π b (Φcan f)) (adelicSymm_ofFinite_inclusion F r p g)

local notation "J₀" => RealizationSummand.completionEmbedding F r T₀ i₀ R hdesc hi I e hc hPD b hb
local notation "Jcan" => LinearIsometry.comp (E) J₀

private theorem range_canonicalEmbedding :
    Set.range Jcan = (cuspidalRealizationClosure F r R : Set L) := by
  have hclosure := realizationClosure_eq_closure_range F r R Φcan
    (canonicalClassMap_isFormClass F r R hPD hi I e hc hdesc)
  calc
    Set.range Jcan = E '' Set.range (J₀) := Set.range_comp (⇑(E)) (⇑(J₀))
    _ = E '' closure (Set.range (Φ)) := congrArg ((⇑(E)) '' ·)
      (RealizationSummand.range_completionEmbedding F r T₀ i₀ R hdesc hi I e hc hPD b hb)
    _ = closure (E '' Set.range (Φ)) := ((E).isometry.isClosedEmbedding.closure_image_eq _).symm
    _ = closure (LinearMap.range Φcan : Set L) := congrArg closure
      (Set.range_comp (⇑(E)) (⇑(Φ))).symm
    _ = _ := (Submodule.topologicalClosure_coe (LinearMap.range Φcan)).symm.trans
      (congrArg (fun M : Submodule ℂ L => (M : Set L)) hclosure)

private theorem canonicalEmbedding_intertwines (a : AdelicGL F n) (x : b.HilbertCompletion) :
    Jcan ((adelicCompletion R χ hχ hRχ b hb).action a x) = π ((eGL).symm a) (Jcan x) :=
  (congrArg (⇑(E)) (RealizationSummand.completionEmbedding_intertwines
    F r T₀ i₀ R hdesc hi I e hc hPD b hb χ hχ hRχ a x)).trans
    (toCanonical_intertwines F r hPD hi I e hc ((eGL).symm a) (J₀ x))

set_option maxHeartbeats 600000 in
private theorem exists_canonicalCompletion_of_splitComponent :
    HasCanonicalRealizationCompletion F r R χ hχ hRχ b hb := by
  exact ⟨Φcan, (E).injective.comp
    (RealizationSummand.classMap_injective F r T₀ i₀ R hdesc hi I e hc hPD),
    realizationClosure_eq_closure_range F r R Φcan
      (canonicalClassMap_isFormClass F r R hPD hi I e hc hdesc),
    canonicalClass_local F r R hPD hi I e hc hdesc, Jcan,
    range_canonicalEmbedding F r R b hb hPD hi I e hc hdesc,
    canonicalEmbedding_intertwines F r R χ hχ hRχ b hb hPD hi I e hc hdesc⟩

end SplitComponent

set_option maxHeartbeats 180000 in
/-- The cuspidal form classes intertwine all finite local actions in canonical quotient `L²`.
The Hilbert completion embeds isometrically onto their closure and intertwines the adelic
action. -/
theorem exists_canonicalRealizationCompletion
    (hdesc : RealizationSummand.HasPositiveDescent F r T₀ i₀ R) :
    HasCanonicalRealizationCompletion F r R χ hχ hRχ b hb := by
  have hs := isSplitComponent_canonicalComponent F GLG
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.1.1.1
  let finiteType : Fintype I := Fintype.ofFinite I
  have hi : Function.Injective (characterRestrict (i₀)) :=
    canonical_characterRestrict_injective F GLG centralSplitTorusCharacter hGL
  have he : (T₀).toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I := e
  have hc : IsCentral (i₀) := hs.1.2
  exact exists_canonicalCompletion_of_splitComponent F r R χ hχ hRχ b hb parabolicDynamic
    hi I he hc hdesc

end Langlands.Automorphic.DiscreteHeckeIsolation
