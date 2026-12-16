import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelPlace
import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelModulus
import Langlands.Covering.KazhdanPatterson.KPRankTwoLineTrace
import Langlands.Global.AdelicRelativeSpectralTransformPlancherel
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.RestrictionSplitCentre
  Langlands.GeneralLinear.BlockShape Langlands.Correspondence Langlands.Unramified
  Langlands.Conductor.UnramifiedPrincipalSeries CompletionPadic

variable {F : Type} [Field F] [NumberField F]
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)
local notation "B" => singletons 2
local notation "J" => GeneralLinearStandardFamily.blockIndex F 2 B
local notation "P" => StandardParabolicFamily.P (family F 2) J
local notation "M" => StandardParabolicFamily.M (family F 2) J
local notation "p" => StandardParabolicFamily.p (family F 2) J
local notation "l" => StandardParabolicFamily.l (family F 2) J
local notation "Λ" => ComplexCharacterParameter F P
local notation "A" => (Fin 2 → Ideles F)
local notation "D" => AdelicGroupPoints F M
local notation "Line" => (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p
private local instance : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

private def twistedPair (χ : D →* ℂˣ) (lam : Λ) : A →* ℂˣ :=
  (χ * (parameterCharacter F P lam).comp (map F M P l).toMonoidHom).comp (diagonalLevi F)

/-- The two characters of a local multiplicative group obtained from a twisted
Levi character by inserting one local coordinate at a time. -/
def leviPlaceCharacters (χ : D →* ℂˣ) (lam : Λ) (v : FinitePlace F) :
    Fin 2 → (padicField v).Carrierˣ →* ℂˣ :=
  fun i => ((twistedPair χ lam).comp (MonoidHom.mulSingle _ i)).comp
    (finiteIdeleInclusion F v).toMonoidHom

theorem leviPlaceCharacters_product (χ : D →* ℂˣ) (lam : Λ) (v : FinitePlace F)
    (b : Borel (F := (padicField v).Carrier) 1) :
    (∏ i, (leviPlaceCharacters χ lam v i (diagonalUnit 1 i b) : ℂ)) =
      (χ (diagonalLevi F (borelIdeles v b)) : ℂ) *
        parameterPower F P lam (map F M P l (diagonalLevi F (borelIdeles v b))) := by
  change (∏ i, (twistedPair χ lam (Pi.mulSingle i (borelIdeles v b i)) : ℂ)) = _
  rw [← Units.coe_prod, ← map_prod, Finset.univ_prod_mulSingle]
  rfl

theorem leviPlaceCharacters_multiplier (χ : D →* ℂˣ) (lam : Λ) (v : FinitePlace F)
    (b : Borel (F := (padicField v).Carrier) 1) :
    (borelMultiplier (padicField v) (leviPlaceCharacters χ lam v) b : ℂ) =
      parameterPower F P (halfModulusParameter F P) (map F M P l (diagonalLevi F (borelIdeles v b))) *
        (χ (diagonalLevi F (borelIdeles v b)) : ℂ) *
        parameterPower F P lam (map F M P l (diagonalLevi F (borelIdeles v b))) := by
  rw [borelMultiplier_norm, leviPlaceCharacters_product, diagonalLevi_halfModulus, mul_assoc]
  simp only [borelIdeles, IdeleAbsoluteValue.coe_full_finiteIdeleInclusion]

private def axis (v : FinitePlace F) (i : Fin 2) : A :=
  Pi.mulSingle i (finiteIdeleInclusion F v (padicField v).canonicalTopologicalData.uniformizerUnit)

private theorem relative_axis (v : FinitePlace F) :
    let h (i : Fin 2) := realParameterPairing F P (relativeBlockParameter F B 0)
      (characterLog F P (map F M P l (diagonalLevi F (axis v i))))
    h 0 = uniformizerLog v / 2 ∧ h 1 = -(uniformizerLog v / 2) := by
  dsimp only
  rw [diagonalLevi_relative, diagonalLevi_relative]
  simp only [axis, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Pi.mulSingle_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), map_one, Units.val_one, NNReal.coe_one,
    Real.log_one, sub_zero, zero_sub, IdeleAbsoluteValue.coe_full_finiteIdeleInclusion,
    uniformizerLog, neg_div, and_self]

private theorem line_scale (er : Line) (v : FinitePlace F) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ t : ℝ, (er (fun _ => t)).val =
      (t / c) • relativeBlockParameter F B 0 := by
  let q : relativeParameterSpace (F := F) p :=
    ⟨relativeBlockParameter F B 0, relativeBlockParameter_mem F B 0⟩
  let x := er.symm q
  have hc : x 0 ≠ 0 := by
    intro hz
    have hx : x = 0 := by funext i; rw [Subsingleton.elim i 0, hz]; rfl
    have hq : relativeBlockParameter F B 0 = 0 := by
      change q.val = _
      rw [← er.apply_symm_apply q, show er.symm q = 0 from hx, map_zero, Submodule.coe_zero]
    have h := (relative_axis v).1
    rw [hq, map_zero] at h
    exact (div_neg_of_neg_of_pos (uniformizerLog_neg v) (by norm_num : (0:ℝ) < 2)).ne h.symm
  refine ⟨x 0, hc, fun t => ?_⟩
  have h : (fun _ : Fin 1 => t) = (t / x 0) • er.symm q := by
    funext i
    change t = t / x 0 * x i
    rw [Subsingleton.elim i 0, div_mul_cancel₀ _ hc]
  rw [h, map_smul, er.apply_symm_apply]
  rfl

/-- For any real linear coordinate on the relative parameter space the two
uniformizer values follow a unitary line with nonzero frequency. -/
theorem unitaryLine_leviPlaceCharacters (er : Line) {χ : D →* ℂˣ}
    (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) (v : FinitePlace F) :
    UnitaryLine (fun t => borelParameters (padicField v)
      (leviPlaceCharacters χ (imaginaryParameter F P (er (fun _ => t)).val) v)) := by
  obtain ⟨c,hc,he⟩ := line_scale er v
  apply UnitaryLine.of_twists (a := (χ (diagonalLevi F (axis v 0)) : ℂ))
    (b := (χ (diagonalLevi F (axis v 1)) : ℂ)) (ω := uniformizerLog v / 2 / c)
    (hχ _) (hχ _) (div_ne_zero (div_ne_zero (uniformizerLog_neg v).ne (by norm_num)) hc)
  intro t
  let H (i : Fin 2) := characterLog F P (map F M P l (diagonalLevi F (axis v i)))
  let x (i : Fin 2) := (χ (diagonalLevi F (axis v i)) : ℂ)
  let y (i : Fin 2) := parameterPower F P (imaginaryParameter F P (er (fun _ => t)).val)
    (map F M P l (diagonalLevi F (axis v i)))
  change x 0 * y 0 = _ ∧ x 1 * y 1 = _
  have hy (i : Fin 2) : y i = Complex.exp
      (↑(t / c * realParameterPairing F P (relativeBlockParameter F B 0) (H i)) * Complex.I) := by
    dsimp only [y, H, parameterPower]
    rw [complexParameterPairing_imaginaryParameter_eq_mul_I, he, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
  rw [hy, hy]
  dsimp only [H]
  have haxis := relative_axis v
  dsimp only at haxis
  rw [haxis.1, haxis.2]
  constructor <;> congr 2 <;> push_cast <;> ring

end Langlands.KazhdanPatterson.RankTwoMoments
