import Langlands.Covering.KazhdanPatterson.KPRankTwoDeterminantTwist
import Langlands.Automorphic.LocalDeterminantCharacter
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.RestrictionSplitCentre
  Langlands.GeneralLinear.BlockShape Langlands.Correspondence Langlands.Unramified
  Langlands.Conductor.UnramifiedPrincipalSeries CompletionPadic

section Local
open Langlands.GeneralLinear
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
variable {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p)
local notation "B" => Borel (F := E.Carrier) 1
local notation "Chars" => Fin 2 → E.Carrierˣ →* ℂˣ

theorem borelParameters_eq_of_multiplier {χ χ' : Chars}
    (h : ∀ b, borelMultiplier E χ b = borelMultiplier E χ' b) :
    borelParameters E χ = borelParameters E χ' := by
  funext i
  let d : Fin 2 → E.Carrierˣ := Pi.mulSingle i E.canonicalTopologicalData.uniformizerUnit
  let b : B := ⟨Iwasawa.diagonalUnits d, by
    change (Matrix.diagonal fun i => (d i : E.Carrier)).IsUpperTriangular
    intro i j hij
    exact Matrix.diagonal_apply_ne _ (ne_of_gt hij)⟩
  have he (j) : diagonalUnit 1 j b = d j := Units.ext (Matrix.diagonal_apply_eq _ j)
  have hp (ξ : Chars) : ∏ j, ξ j (diagonalUnit 1 j b) = borelParameters E ξ i := by
    rw [Finset.prod_eq_single i]
    · simp [he, d, borelParameters]
    · intro j _ hj
      simp [he, d, Pi.mulSingle_eq_of_ne hj]
    · simp
  have hm := h b
  unfold borelMultiplier at hm
  rw [hp, hp] at hm
  exact mul_left_cancel hm

end Local

variable {F : Type} [Field F] [NumberField F]
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)
local notation "B" => singletons 2
local notation "J" => GeneralLinearStandardFamily.blockIndex F 2 B
local notation "P" => StandardParabolicFamily.P (family F 2) J
local notation "M" => StandardParabolicFamily.M (family F 2) J
local notation "p" => StandardParabolicFamily.p (family F 2) J
local notation "l" => StandardParabolicFamily.l (family F 2) J
local notation "Λ" => ComplexCharacterParameter F P
local notation "D" => AdelicGroupPoints F M
local notation "Line" => (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p
private local instance : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
open Langlands.Automorphic.GroupSchemeFunctions
local notation "u" => StandardParabolicFamily.iU (family F 2) J
local notation "H" => AdelicGroupPoints F G
variable (V : Finset (FinitePlace F))
local notation "W" => {v // v ∉ V}

/-- A pair of systems obtained from the two chosen local uniformizer values
of global idèle class characters. -/
def IsHeckePair (z : W → Pair) : Prop :=
  ∃ χ : Fin 2 → HeckeCharacter F, ∀ w i, z w i = (χ i).finiteUniformizerValue w.val

theorem HasOutsideType.unique {φ : H → ℂ} {z z' : W → Pair}
    (h : HasOutsideType V z φ) (h' : HasOutsideType V z' φ) (hne : φ ≠ 0) : z = z' := by
  obtain ⟨g,hg⟩ := Function.ne_iff.mp hne
  funext w
  obtain ⟨χ,he,hχ⟩ := h w
  obtain ⟨χ',he',hχ'⟩ := h' w
  rw [← he, ← he']
  exact borelParameters_eq_of_multiplier _ fun b => Units.ext
    (mul_right_cancel₀ hg ((hχ b g).symm.trans (hχ' b g)))

private theorem hecke_of_diagonal {φ : H → ℂ} {χ : D →* ℂˣ}
    (h : IsInducingCharacter p l φ χ) (i : Fin 2) :
    ∃ ξ : HeckeCharacter F, ∀ a, ξ.onIdeles a = diagonalComponent F χ i a := by
  let c := diagonalComponent F χ i
  have hv : Continuous fun x => (c x : ℂ) :=
    h.1.comp ((continuous_diagonalLevi F).comp (continuous_mulSingle (A := fun _ : Fin 2 => Ideles F) i))
  have hc : Continuous c := Units.continuous_iff.mpr ⟨hv, by
    simpa only [Function.comp_def, map_inv] using hv.comp continuous_inv⟩
  have hr (a : Fˣ) : c (diagonalUnits F a) = 1 := by
    apply h.2.2.2.1
    convert diagonalLevi_rational F (Pi.mulSingle i a) using 2
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [Pi.mulSingle_eq_of_ne hj]
  exact ⟨HeckeCharacter.ofIdeleCharacter ⟨c,hc⟩ hr, fun _ => rfl⟩

/-- Specialization at the fixed parameter of the relative Weyl action. -/
theorem IsInducingCharacter.heckePair {φ : H → ℂ} {χ : D →* ℂˣ}
    (h : IsInducingCharacter p l φ χ) : IsHeckePair V (outsideParameters V χ 0) := by
  choose ξ hξ using hecke_of_diagonal h
  refine ⟨ξ, fun w i => ?_⟩
  let a := finiteIdeleInclusion F w.val (padicField w.val).canonicalTopologicalData.uniformizerUnit
  let m := diagonalLevi F (Pi.mulSingle i a)
  apply Units.ext
  change (χ m : ℂ) * parameterPower F P 0 (map F M P l m) = ((ξ i).onIdeles a : ℂ)
  rw [InducedInnerProductIntegrable.parameterPower_zero, mul_one, hξ]
  rfl

section Family
local notation "𝓕" => family F 2
local notation "P[" T "]" => StandardParabolicFamily.P (𝓕) T
local notation "p[" T "]" => StandardParabolicFamily.p (𝓕) T
local notation "l[" T "]" => StandardParabolicFamily.l (𝓕) T
local notation "u[" T "]" => StandardParabolicFamily.iU (𝓕) T

/-- On a nonzero Levi eigenform, any outside parameter assignment for the
untwisted section gives the uniformizer values of two Hecke characters. -/
theorem heckePair_at_empty (S : Langlands.Global.StandardIndex F G (𝓕).i (𝓕).ν)
    (hS : Subtype.val S = ∅) {K : Subgroup H} (hK : IsIwasawaCompact p[S] K)
    {φ : H → ℂ} (hne : φ ≠ 0) (he : LeviEigenform p[S] l[S] φ)
    (hs : IsSplitComponentEquivariant p[S] l[S] φ)
    (hv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F p[S] u[S] l[S]) φ)
    {z : W → Pair} (hz : HasOutsideType V z (hK.parameterTwist φ 0)) : IsHeckePair V z := by
  have h : S = GeneralLinearStandardFamily.blockIndex F 2 (singletons 2) :=
    Subtype.ext (hS.trans (singletonBlockIndex_empty F).symm)
  subst S
  obtain ⟨χ,hχ⟩ := he.inducingCharacter ((𝓕).isCompatible J).levi.isConnectedReductive hs hv
  have ht : hK.parameterTwist φ 0 = φ := by
    funext g
    change φ g * Complex.exp (complexParameterPairing F P 0 (hK.height g)) = φ g
    simp
  rw [HasOutsideType.unique V hz (hχ.hasOutsideType V hK hv 0) (ht.trans_ne hne)]
  exact hχ.heckePair V

end Family
end Langlands.KazhdanPatterson.RankTwoMoments
