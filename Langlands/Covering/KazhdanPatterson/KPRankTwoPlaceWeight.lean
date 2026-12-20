import Langlands.Covering.KazhdanPatterson.KPRankTwoPlaceCutoff
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitAffineOrbit
import Batteries.Tactic.OpenPrivate
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GeneralLinear (torusCoords affinePointsEquiv_comp_diagonalTorus
  diagonalMatrixUnits)
open Langlands.QuotientIntegration NumberField
open private torusPoint torusPoint_matrix from Langlands.Covering.KazhdanPatterson.KPRankTwoSplitHeightLine
variable (F : Type) [Field F] [NumberField F]
local notation "𝕜" => CommRingCat.of F
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) 𝕜
local notation "H" => AdelicGroupPoints F G
local notation "𝓕" => family F 2
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
local notation "hG" => (StandardParabolicFamily.connectedReductive 𝓕)
local notation "hi" => (StandardParabolicFamily.maximalSplit 𝓕)
local notation "D" => (StandardParabolicFamily.coroots 𝓕)
local notation "α₀" => Subtype.val (borelRoot F)
local notation "ι₀" => StandardParabolicFamily.i 𝓕
local notation "ν₀" => StandardParabolicFamily.ν 𝓕
local notation "Y" => corootVector D α₀
local notation "T" => StandardParabolicFamily.T 𝓕
local notation "e" => adelicHomeomorph F 2
local notation "δ" => diagonalMatrixUnits (n := Fin 2) (Adeles F)
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Z" => ordinaryDiagonal F
local notation "π₀" => leftQuotientMap Z

/-- A diagonal adelic matrix is still diagonal when restricted to one place. -/
theorem placePart_diagonal (v : Place F) (u : Fin 2 → Ideles F) :
    ∃ u' : Fin 2 → Ideles F, placePart F G v ((e).symm (δ u)) = (e).symm (δ u') := by
  have : IsAffineHom (T).X.hom := (hi).isSplitSubtorus.1.isAffineHom
  have : IsAffine (T).X.left := isAffine_of_isAffineHom (T).X.hom
  rw [← torusPoint_matrix, placePart_map]
  let t := placePart F (T).toGrp v (torusPoint F u)
  refine ⟨fun i => torusCoords (n := Fin 2) (R := 𝕜) (A := Adeles F) t ⟨i⟩, ?_⟩
  apply (e).injective
  rw [(e).apply_symm_apply]
  change GroupScheme.GeneralLinear.affinePointsEquiv (Fin 2) 𝕜 (CommAlgCat.of F (Adeles F))
    (t ≫ (GroupScheme.GeneralLinear.diagonalTorus (Fin 2) 𝕜).hom.hom) = _
  rw [affinePointsEquiv_comp_diagonalTorus]
  rfl

attribute [local irreducible] family
variable {K : Subgroup (AdelicGroupPoints F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (family F 2).i (family F 2).ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F (family F 2).i (family F 2).ν ∅))
local notation "z₀" => placeCutoffCoordinate hi hK hρ α₀ Y

/-- The contribution of a single place to the sum of the two flag heights. -/
def placeSplitWeight (v : Place F) (x : H) : ℝ := z₀ v x + z₀ v (splitSwap F * x)

local notation "w" => placeSplitWeight F hK hρ

theorem continuous_placeSplitWeight (v : Place F) : Continuous (w v) := by
  have hz := continuous_placeCutoffCoordinate hi hK hρ α₀ Y v
  exact hz.add (hz.comp (continuous_const.mul continuous_id))

theorem placeSplitWeight_congr (v : Place F) {x y : H}
    (h : atPlace F G v x = atPlace F G v y) : w v x = w v y := by
  have he : placePart F G v x = placePart F G v y := congrArg (ofPlaceContinuous F G v) h
  simp only [placeSplitWeight, placeCutoffCoordinate, map_mul, he]

variable (hmax : IsMaximalCompactSubgroup F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)) K)
include hmax in
theorem hasSum_placeSplitWeight (x : H) :
    HasSum (fun v => w v x) (splitWeight F hK hρ x) :=
  (hasSum_placeCutoffCoordinate hi hK hρ α₀ Y hmax x).add
    (hasSum_placeCutoffCoordinate hi hK hρ α₀ Y hmax (splitSwap F * x))

include hmax in
theorem eventually_placeSplitWeight_eq_zero {A : Set H} (hA : IsCompact A) :
    ∀ᶠ v : Place F in cofinite, ∀ x ∈ A, w v x = 0 := by
  have hB := hA.image (show Continuous fun x : H => splitSwap F * x from continuous_const.mul continuous_id)
  filter_upwards [eventually_placeCutoffCoordinate_eq_zero hi hK hρ α₀ Y hmax hA,
    eventually_placeCutoffCoordinate_eq_zero hi hK hρ α₀ Y hmax hB] with v h₁ h₂ x hx
  rw [placeSplitWeight, h₁ x hx, h₂ _ ⟨x, hx, rfl⟩, zero_add]

include hmax in
theorem placeSplitWeight_diagonal (v : Place F) (u : Fin 2 → Ideles F) (x : H) :
    w v ((e).symm (δ u) * x) = w v x := by
  let a := (e).symm (δ u)
  let b := placePart F G v a
  have hb : splitWeight F hK hρ (b * x) = splitWeight F hK hρ x := by
    obtain ⟨u', hu⟩ := placePart_diagonal F v u
    exact (congrArg (fun y => splitWeight F hK hρ (y * x)) hu).trans
      (splitWeight_diagonal F hK hρ u' x)
  have hs := (hasSum_placeSplitWeight F hK hρ hmax (b * x)).sub
    (hasSum_placeSplitWeight F hK hρ hmax x)
  have he (j : Place F) (hj : j ≠ v) : w j (b * x) - w j x = 0 := by
    apply sub_eq_zero.mpr
    apply placeSplitWeight_congr
    rw [map_mul, show atPlace F G j b = 1 from atPlace_placePart_of_ne F G hj a, one_mul]
  have hsum := (hasSum_single (f := fun j => w j (b * x) - w j x) v he).unique hs
  rw [hb, sub_self] at hsum
  refine Eq.trans ?_ (sub_eq_zero.mp hsum)
  apply placeSplitWeight_congr
  rw [map_mul, map_mul, show atPlace F G v b = atPlace F G v a from atPlace_placePart F G v a]

/-- The local weight, translated and descended to the ordinary diagonal quotient. -/
def placeSplitOrbitWeight (b : H) (v : Place F) :
    LeftQuotient Z → ℝ :=
  LeftCosetSpace.lift Z (fun g => w v (translatedBase F b g)) (by
    intro z g
    rw [translatedBase_mul, ← diagonalIdeles_val F z, placeSplitWeight_diagonal F hK hρ hmax])

local notation "W" => placeSplitOrbitWeight F hK hρ hmax

theorem placeSplitOrbitWeight_mk (b : H) (v : Place F) (g : N) :
    W b v (π₀ g) = w v (translatedBase F b g) := rfl

theorem continuous_placeSplitOrbitWeight (b : H) (v : Place F) : Continuous (W b v) :=
  (LeftCosetSpace.continuous_iff Z).mpr
    ((continuous_placeSplitWeight F hK hρ v).comp (continuous_translatedBase F b))

theorem hasSum_placeSplitOrbitWeight (b : H) (q : LeftQuotient Z) :
    HasSum (fun v => W b v q) (splitOrbitWeight F hK hρ b q) := by
  induction q using Quotient.inductionOn with
  | _ g => exact hasSum_placeSplitWeight F hK hρ hmax (translatedBase F b g)

end Langlands.KazhdanPatterson.RankTwoMoments
