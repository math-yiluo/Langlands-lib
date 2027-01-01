import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelFiniteProof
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

variable {F : Type} [Field F] [NumberField F]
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

private theorem discriminant_of_ratio (z : Pair) (x y : ℂ)
    (h : (z 0 : ℂ) * y = (z 1 : ℂ) * x) (he : x * y = 1) :
    trace z ^ 2 * det z ^ (-1 : ℤ) - 4 = (x - y)^2 := by
  let a := (z 0 : ℂ)
  let b := (z 1 : ℂ)
  change a * y = b * x at h
  have h₁ : (a*y)*(x-y) = a-b := by
    calc
      _ = a*(x*y) - (a*y)*y := by ring
      _ = a-b := by rw [he, h, mul_assoc b, he]; ring
  have h₂ : (a*y)^2 = a*b := by
    rw [sq]
    calc
      _ = (a*y)*(b*x) := congrArg ((a*y)*·) h
      _ = a*b*(x*y) := by ring
      _ = a*b := by rw [he, mul_one]
  have h₃ := congrArg (fun q : ℂ => q^2) h₁
  rw [mul_pow, h₂] at h₃
  change (a+b)^2 * (a*b)^(-1 : ℤ) - 4 = _
  rw [zpow_neg, zpow_one, ← div_eq_mul_inv, sub_eq_iff_eq_add,
    div_eq_iff (mul_ne_zero (z 0).ne_zero (z 1).ne_zero)]
  linear_combination -h₃

section Family
local notation "J" => GeneralLinearStandardFamily.blockIndex F 2 (singletons 2)
local notation "P" => StandardParabolicFamily.P (family F 2) J
local notation "M" => StandardParabolicFamily.M (family F 2) J
local notation "l" => StandardParabolicFamily.l (family F 2) J
local notation "P[" T "]" => StandardParabolicFamily.P (𝓕) T
local notation "p[" T "]" => StandardParabolicFamily.p (𝓕) T
local notation "l[" T "]" => StandardParabolicFamily.l (𝓕) T
local notation "u[" T "]" => StandardParabolicFamily.iU (𝓕) T

/-- At a fixed outside place the speed in the normalized discriminant is
independent of the determinant character of the inducing vector. -/
theorem borelTwistSpeed (V : Finset (FinitePlace F)) (w : {v // v ∉ V})
    (S : Langlands.Global.StandardIndex F G (𝓕).i (𝓕).ν) (hS : Subtype.val S = ∅)
    {K : Subgroup H} (hK : IsIwasawaCompact p[S] K)
    (er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p[S]) :
    ∃ s : ℝ, ∀ (φ : H → ℂ) (z : ℝ → {v // v ∉ V} → Pair),
      BorelDeterminantType S φ → φ ≠ 0 →
      IsLeftInvariantUnder F G (parabolicQuotientSubgroup F p[S] u[S] l[S]) φ →
      (∀ t : ℝ, HasOutsideType V (z t)
        (hK.parameterTwist φ (imaginaryParameter F P[S] (er (fun _ => t)).val))) →
      ∀ t : ℝ, trace (z t w) ^ 2 * det (z t w) ^ (-1 : ℤ) - 4 =
        (Complex.exp (↑(2 * s * t) * Complex.I) - Complex.exp (↑(2 * -s * t) * Complex.I))^2 := by
  have hs : S = J := Subtype.ext (hS.trans (singletonBlockIndex_empty F).symm)
  subst S
  let a := finiteIdeleInclusion F w.val (padicField w.val).canonicalTopologicalData.uniformizerUnit
  let m (i : Fin 2) := diagonalLevi F (Pi.mulSingle i a)
  let r (i : Fin 2) := realParameterPairing F P (er (fun _ => 1)).val
    (characterLog F P (map F M P l (m i)))
  let s := (r 0 - r 1) / 4
  refine ⟨s,fun φ z hd hn hv hz t => ?_⟩
  have hz₀ : HasOutsideType V (z 0) (hK.parameterTwist φ 0) := by
    have h := hz 0
    rw [show (fun _ : Fin 1 => (0 : ℝ)) = 0 from rfl, map_zero] at h
    simpa using h
  have h₀ := BorelDeterminantType.equal_roots V J hS hK hd hn hv hz₀ w
  obtain ⟨χ,_,hχ,_,_⟩ := hd
  have hval (b : ℝ) (i : Fin 2) : (z b w i : ℂ) = (χ (m i) : ℂ) *
      Complex.exp (↑(b * r i) * Complex.I) := by
    let x := imaginaryParameter F P (er (fun _ => b)).val
    have hne : hK.parameterTwist φ x ≠ 0 := by
      obtain ⟨g,hg⟩ := Function.ne_iff.mp hn
      exact Function.ne_iff.mpr ⟨g, mul_ne_zero hg (hK.heightPower_ne_zero x g)⟩
    rw [HasOutsideType.unique V (hz b) (hχ.hasOutsideType V hK hv x) hne]
    change (χ (m i) : ℂ) * parameterPower F P x (map F M P l (m i)) = _
    dsimp only [parameterPower,x,r]
    rw [complexParameterPairing_imaginaryParameter_eq_mul_I,
      show (fun _ : Fin 1 => b) = b • (fun _ => (1 : ℝ)) by ext; simp,
      map_smul, Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hχ₀ : χ (m 0) = χ (m 1) := by
    apply Units.ext
    have h := congrArg (fun a : ℂˣ => (a : ℂ)) h₀
    simpa [hval] using h
  apply discriminant_of_ratio
  · rw [hval,hval,hχ₀,mul_assoc (χ (m 1) : ℂ),mul_assoc (χ (m 1) : ℂ),← Complex.exp_add,← Complex.exp_add]
    apply congrArg ((χ (m 1) : ℂ) * ·)
    apply congrArg Complex.exp
    unfold s
    push_cast
    ring
  · rw [← Complex.exp_add, show (↑(2 * s * t) : ℂ) * Complex.I +
        ↑(2 * -s * t) * Complex.I = 0 by push_cast; ring, Complex.exp_zero]

end Family
end Langlands.KazhdanPatterson.RankTwoMoments
