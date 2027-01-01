import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelAsymptotic
import Langlands.Covering.KazhdanPatterson.KPRankTwoWeylDifferenceStatement

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj CompactlySupported _root_.Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.RestrictionSplitCentre
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.ArthurParabolicSpaces
  Langlands.Global.ArthurTruncation Langlands.GroupScheme.RealTorusSpace

variable (F : Type) [Field F] [NumberField F]
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)
local notation "H" => AdelicGroupPoints F G
local notation "𝓕" => family F 2
private local instance : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
local notation "hG" => (StandardParabolicFamily.connectedReductive 𝓕)
local notation "hi" => (StandardParabolicFamily.maximalSplit 𝓕)
local notation "D" => (StandardParabolicFamily.coroots 𝓕)
local notation "α₀" => Subtype.val (borelRoot F)
local notation "ι₀" => StandardParabolicFamily.i 𝓕
local notation "ν₀" => StandardParabolicFamily.ν 𝓕

/-- The continuous cutoff diagonal for smooth tests has a Weyl expansion at
any chosen outside place, with one cutoff family for all tests and words. -/
def BorelSmooth : Prop :=
  ∃ (K : Subgroup H) (hK₀ : IsIwasawaCompact (Standard.parabolicHom ι₀ ν₀ ∅) K)
    (hρ : Function.Bijective (restrictToTorus F ι₀ ν₀ ∅)),
    IsMaximalCompactSubgroup F G K ∧
    let C := canonicalHeightCutoff hG hi hK₀ hρ α₀ (corootVector D α₀)
    (∀ R, MeasurableSet (C R)) ∧ (∀ R, IsCompact (C R)) ∧
    Tendsto (fun R => canonicalMeasure F G (C R)ᶜ) atTop (𝓝 0) ∧
    ∀ V : Finset (FinitePlace F),
    let W := {v // v ∉ V}
    ∀ u : C_c(H, ℂ), IsAdelicTestFunction F G u → LeftFixedOutside V u →
    ∃ U : List (W × ℕ × ℤ) → C_c(H, ℂ), (∀ l, IsAdelicTestFunction F G (U l)) ∧
      (∀ l, RealizesSectionWord V l u (U l)) ∧
    ∀ v : C_c(H, ℂ), IsAdelicTestFunction F G v → ∀ w : W,
      let T := fun R l => continuousDiagonal (discreteSpectrum F G hG)
        (canonicalRow hG (U l)) (canonicalRow hG v) (C R)
      KPWeylLineExpansion w T ∧ LineAsymptotic atTop id (fun R l =>
        T R ((w,4,-2) :: l) - 8 * T R ((w,2,-1) :: l) + 16 * T R l)

/-- Ordinary Borel cutoff expansion over every number field for smooth test pairs. -/
def KPRankTwoBorelSmoothStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], BorelSmooth F

end Langlands.KazhdanPatterson.RankTwoMoments
