import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryCutoff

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

open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula
  Langlands.Automorphic.DiscreteHeckeIsolation

/-- Smooth single-test expansion at the canonical height cutoffs. The same
correction works with every scaled test realizing a given word operator. -/
def OrdinarySmoothCutoff : Prop :=
  ∃ (K : Subgroup H) (hK₀ : IsIwasawaCompact (Standard.parabolicHom ι₀ ν₀ ∅) K)
    (hρ : Function.Bijective (restrictToTorus F ι₀ ν₀ ∅)),
    IsMaximalCompactSubgroup F G K ∧
    let C := canonicalHeightCutoff hG hi hK₀ hρ α₀ (corootVector D α₀)
    ∃ hm : ∀ R, MeasurableSet (C R), (∀ R, IsCompact (C R)) ∧
    Tendsto (fun R => canonicalMeasure F G (C R)ᶜ) atTop (𝓝 0) ∧
    ∀ V : Finset (FinitePlace F),
    let W := {v // v ∉ V}
    let Words := List (W × ℕ × ℤ)
    ∀ f : C_c(H, ℂ), IsAdelicTestFunction F G f → LeftFixedOutside V f →
    ∀ (B : CanonicalL2 F 1 →L[ℂ] CanonicalL2 F 1) (a : ℂ), B = a • ordinaryAction f →
    ∃ J : ℝ → Words → ℂ,
      (∀ w : W, LineAsymptotic atTop id (fun R l =>
        J R ((w,4,-2) :: l) - 8 * J R ((w,2,-1) :: l) + 16 * J R l)) ∧
      ∀ l : Words,
      let T := ordinaryWordOperator V l * B
      IsTraceClass (ordinaryDiscrete (K := F) T) →
      ∀ (g : C_c(H, ℂ)) (b : ℂ), T = b • ordinaryAction g → ∀ R,
        ordinaryCutoffTrace (K := F) T (hm R) + J R l =
          b * ∫ x in C R, canonicalPeriod hG g x ∂canonicalMeasure F G

/-- The ordinary rank-two smooth cutoff expansion over every number field. -/
def KPRankTwoOrdinarySmoothCutoffStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], OrdinarySmoothCutoff F

end Langlands.KazhdanPatterson.RankTwoMoments
