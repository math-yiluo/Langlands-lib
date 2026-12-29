import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelContinuous

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj NNReal CompactlySupported
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.RestrictionSplitCentre
  Langlands.GeneralLinear.BlockShape Langlands.Correspondence Langlands.Unramified
  Langlands.Conductor.UnramifiedPrincipalSeries CompletionPadic

open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.ArthurParabolicSpaces
  Langlands.Global.ArthurTruncation Langlands.Aubert.General.RepresentedParabolic

variable (F : Type) [Field F] [NumberField F]
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)
local notation "H" => AdelicGroupPoints F G
local notation "𝓕" => family F 2
private local instance : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
open Filter Langlands.GroupScheme.RealTorusSpace
open scoped Classical Real _root_.Topology
attribute [local irreducible] inducedHilbertSpace relativeSymmetricFamilySpace
local notation "hG" => (StandardParabolicFamily.connectedReductive 𝓕)
local notation "hi" => (StandardParabolicFamily.maximalSplit 𝓕)
local notation "D" => (StandardParabolicFamily.coroots 𝓕)
local notation "α₀" => Subtype.val (borelRoot F)
local notation "ι₀" => StandardParabolicFamily.i 𝓕
local notation "ν₀" => StandardParabolicFamily.ν 𝓕
open Langlands.Automorphic

/-- Borel asymptotics for left-finite archimedean tests with fixed coefficients
supported on pairs with equal roots at every outside place. -/
def BorelFinite : Prop :=
  ∃ (K : Subgroup H) (hK₀ : IsIwasawaCompact (Standard.parabolicHom ι₀ ν₀ ∅) K)
    (hρ : Function.Bijective (restrictToTorus F ι₀ ν₀ ∅)),
    IsMaximalCompactSubgroup F G K ∧
    let C := canonicalHeightCutoff hG hi hK₀ hρ α₀ (corootVector D α₀)
    (∀ R, MeasurableSet (C R)) ∧ (∀ R, IsCompact (C R)) ∧
    Tendsto (fun R => canonicalMeasure F G (C R)ᶜ) atTop (𝓝 0) ∧
    ∀ V : Finset (FinitePlace F),
    let W := {v // v ∉ V}
    ∃ (I : Type) (z : I → W → Pair),
      (∀ j w, Hermitian (z j w) ∧ ‖trace (z j w)‖ ≤ 2) ∧ (∀ j, IsHeckePair V (z j)) ∧
      ∀ u : C_c(H, ℂ), IsAdelicTestFunction F G u →
        IsLeftFiniteTestFunction F G (K.comap (ofInfinite F G).toMonoidHom) u → LeftFixedOutside V u →
      ∃ U : List (W × ℕ × ℤ) → C_c(H, ℂ), (∀ l, IsAdelicTestFunction F G (U l)) ∧
        (∀ l, RealizesSectionWord V l u (U l)) ∧
      ∀ v : C_c(H, ℂ), IsAdelicTestFunction F G v →
        IsLeftFiniteTestFunction F G (K.comap (ofInfinite F G).toMonoidHom) v →
      let T := fun R l =>
        continuousDiagonal (discreteSpectrum F G hG) (canonicalRow hG (U l)) (canonicalRow hG v) (C R)
      ∃ c : I → ℂ, Summable c ∧ (∀ j, c j ≠ 0 → ∀ w, z j w 0 = z j w 1) ∧
        LineAsymptotic atTop id (fun R l => T R l - ∑' j, word l (z j) * c j) ∧
        ∀ w : W, LineAsymptotic atTop id (fun R l =>
          T R ((w,2,0) :: l) - 4 * T R ((w,0,1) :: l))

/-- Uniform ordinary Borel asymptotics over number fields. -/
def KPRankTwoBorelFiniteStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], BorelFinite F

end Langlands.KazhdanPatterson.RankTwoMoments
