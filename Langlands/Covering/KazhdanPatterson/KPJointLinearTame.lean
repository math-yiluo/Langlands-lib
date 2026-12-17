import Langlands.Covering.KazhdanPatterson.KPJointLinearLetters
import Langlands.Covering.KazhdanPatterson.KPJointCoverTrace
import Langlands.Covering.KazhdanPatterson.KPArchFiniteLevel
import Langlands.Covering.KazhdanPatterson.KPTraceAmbientWord
import Langlands.Global.FiniteAdelicGL.BlockInductionNormalization

/-! # The ordinary spherical action of a mixed word -/
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation CompletionPadic
open Langlands.Unramified Langlands.Correspondence

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

namespace RankTwoMoments

variable {K : Type} [Field K] [NumberField K]

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (1 + 1))
local notation "H" => CanonicalL2 K 1

open RestrictedTensor KPArchRadial KPTraceCoverData GeneralLinearGroupPoints
open NumberField hiding FinitePlace InfinitePlace
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace

variable (V : Finset (FinitePlace K))
local notation "W" => {v : FinitePlace K // v ∉ V}
local notation "A" w:max => SphericalHeckeAlgebra (padicField (w : W).val) 1
local notation "Y" => ordinaryHecke (K := K) V
local notation "q" => fun w : W => (padicField w.val).canonicalTopologicalData.residueCardinality

/-- Normalization of the ordered letters in the ordinary completion model. -/
def ordinaryWordScale (l : List (W × ℕ × ℤ)) : ℂ := tameScale q l

theorem ordinaryWordScale_eq (l : List (W × ℕ × ℤ)) :
    ordinaryWordScale V l = jointMomentScale V l := by
  refine congrArg (fun a => tameScale a l) (funext fun w => ?_)
  change (padicField w.val).canonicalTopologicalData.residueCardinality =
    LocalField.residueCardinality (HeightOneSpectrum.adicAbv K w.val).Completion
  rw [canonicalResidueCardinality_eq_absNorm, LocalField.residueCardinality,
    Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact (finitePlaceCompletion_residueField_card w.val).symm

local notation "π" => canonicalL2BoundedRightAction hGL
local notation "j" w:max => kpLinearPlaceMap K 1 (w : W).val
local notation "G" v:max => FiniteLocalGL K (1 + 1) v
local notation "m" v:max => sphericalHaar (padicField v) 1
private local instance (v : FinitePlace K) : SecondCountableTopology (G v) :=
  (padicField v).canonicalTopologicalData.generalLinearSecondCountableTopology (1 + 1)
private local instance (v : FinitePlace K) : LocallyCompactSpace (G v) :=
  (padicField v).canonicalTopologicalData.generalLinearLocallyCompactSpace (1 + 1)
private local instance (v : FinitePlace K) : (m v).IsHaarMeasure := sphericalHaar_isHaar (padicField v) 1

local notation "L" w:max => Hecke.HeckeAlgebra.Corner.toHeckeAlgebra (m (w : W).val)
  (sphericalOpenSubgroup (padicField (w : W).val) 1) (sphericalOpenSubgroup_isCompact (padicField (w : W).val) 1)
local notation "B" w:max => finiteAction (m (w : W).val) ((π).comp (j w))
  (fun g => norm_canonicalL2RightAction hGL ((j w) g))
  (fun x => (continuous_ordinaryAction (w : W).val x).aestronglyMeasurable)

private theorem ordinary_finite (w : W) (f : A w) : Y w f = (B w) ((L w) f) := by
  rfl

theorem ordinaryHecke.mul (w : W) (f g : A w) : Y w (f*g) = Y w f * Y w g := by
  rw [ordinary_finite, ordinary_finite, ordinary_finite, map_mul, finiteAction_mul]

theorem ordinaryHecke.smul (w : W) (z : ℂ) (f : A w) : Y w (z • f) = z • Y w f := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ordinary_finite, ordinary_finite, _root_.smul_apply]
  change (∫ g, (z * ((L w) f) g) • π ((j w) g) x ∂m w.val) =
    z • (∫ g, ((L w) f) g • π ((j w) g) x ∂m w.val)
  simp only [mul_smul, integral_smul]

theorem ordinaryHecke.comm (w v : W) (h : w ≠ v) (f : A w) (g : A v) :
    Commute (Y w f) (Y v g) := by
  rw [ordinary_finite, ordinary_finite]
  refine finiteAction_commute _ _ _ _ _ _ fun x =>
    (finiteAction_commute _ _ _ _ _ _ fun y => ?_).symm
  exact ofPlace_act_comm (F := K) («G» := GLG) («π» := π) v.val w.val
    (fun e => h (Subtype.ext e.symm)) ((localGLEquiv K (1 + 1) (.inr v.val)).symm y)
    ((localGLEquiv K (1 + 1) (.inr w.val)).symm x)

theorem ordinaryWordOperator.letters (T : H →L[ℂ] H)
    (ht : ∀ v ∉ V, ∀ x, ∀ g ∈ sphericalSubgroup (padicField v) 1,
      canonicalL2LocalAction K 1 v g (T x) = T x) (l : List (W × ℕ × ℤ)) :
    ordinaryWordOperator V l * T = jointMomentScale V l •
      (kpTraceAmbientWord (r := 1) (tameLetters l) * T) := by
  have hu : ∀ w : W, Y w 1 * T = T := fun w =>
    kpLinearHilbertHecke_one_mul _ _ _ _ T w (ht w.val w.property)
  rw [← ordinaryWordScale_eq]
  exact ordinaryProduct_letters (Y) (ordinaryHecke.mul V) (ordinaryHecke.smul V)
    (fun w v h => ordinaryHecke.comm V w v h 1) T hu l

end RankTwoMoments
end Langlands.KazhdanPatterson
