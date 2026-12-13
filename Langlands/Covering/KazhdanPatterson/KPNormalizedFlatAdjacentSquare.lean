import Langlands.Covering.KazhdanPatterson.KPStarCommonStripSquare
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatCompactFiniteCocycle
import Langlands.Covering.KazhdanPatterson.KPAdelicStoneVonNeumannProof
import Langlands.Covering.KazhdanPatterson.KPContinuousStarCharacter
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueLocalFactorizationProof
import Langlands.Covering.KazhdanPatterson.KPStarCharacterExistence
import Langlands.Covering.KazhdanPatterson.KPStarWeylTransport
import Langlands.Covering.KazhdanPatterson.KPRootPowerHeckeExistence

/-! # The square of a normalized adjacent intertwiner on the common strip -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson
open Filter _root_.MeasureTheory Set
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Analysis.SeveralComplex Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global
open Langlands.Global.CompletionPadic Langlands.Global.HeckeFunctionalEquation
open Langlands.Global.AdelicCoordinateExhaustion
open Langlands.HarmonicAnalysis Langlands.LocalFactor.Archimedean Langlands.LocalFactor.PadicAbelian
open NormalizedIntertwiningOperator
open NormalizedTwoCocycle.Extension (projection)
open Function IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open scoped Classical RestrictedProduct
set_option synthInstance.maxSize 256
attribute [local instance] trivialCoefficientAction

universe u
namespace WeilHilbertSymbol

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ q : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K q)))
  (ρ : ∀ q : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker →* rootsOfUnity n K)
  {J : ∀ q : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin ((m + 1) + 1)) (placeCompletion K q))}
  (hJ : ∀ q ∈ kpNumberFieldTamePlaces (K := K) n,
    J q = integralSpecialLinear ((m + 1) + 1) (kpNumberFieldIntegralRings q))
  (s : ∀ q : KTheory.NumberFieldPlace K, J q →* (steinbergPushoutCocycle (hc q) (ρ q)).Extension)
  (hs : ∀ q (x : J q), (s q x).right = x.val)
  (hcoeff : ∀ (q : KTheory.NumberFieldPlace K) (α : TypeARoot ((m + 1) + 1))
    (a b : (placeCompletion K q)ˣ),
    ρ q (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ q a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection (m + 1) K))

set_option hygiene false in
local notation "D₀" =>
  kpNumberFieldAdelicCocycleData (K := K) (n := n) (r := m + 1) hζ c hc ρ (J := J) hJ s hs
local notation "σ" => kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
local notation "hσ" => kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor
local notation "p" => kpNumberFieldAdelicProjection D₀
set_option quotPrecheck false in
local notation "E" => (D₀).cocycle.Extension
set_option quotPrecheck false in
local notation "hA" => (fun b : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (b : Kˣ)).mp b.property))

variable [∀ q, TopologicalSpace ((D₀).localCocycle q).Extension]
  [∀ q, IsTopologicalGroup ((D₀).localCocycle q).Extension]
  (hOpen : ∀ᶠ q in cofinite, IsOpen ((D₀).liftedLevel q : Set ((D₀).localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection ((D₀).localCocycle q)))
  (ε : rootsOfUnity n K →* ℂˣ)

local notation "Γ" => kpEisensteinSections D₀ c σ hOpen hπ hA hσ

local notation "r" => (m + 1)
local notation "T" => kpAdelicTorusPreimage D₀
local notation "Z" => kpPowerCenterPreimage D₀ c
local notation "Hs" H:arg => kpAdelicLocalProduct D₀ H
local notation "Q" H:arg => kpStarQuotient D₀ c σ H

private local instance : MeasurableSpace (Adeles K) := borel _

private abbrev strip (n : ℕ) {rank : ℕ} (l : Fin rank → ℝ) : Set (Fin rank → ℂ) :=
  {ν | ∀ k m : Fin rank, k < m → (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1}

variable
  (μ : Measure (Adeles K)) (N : Equiv.Perm (Fin (m + 1)) → (E → ℂ) → E → ℂ)

set_option maxRecDepth 3500 in
set_option maxHeartbeats 2500000 in
/-- On the Weil cover, an adjacent intertwiner squares to the identity on flat
values whenever both parameters lie in the corresponding strips. -/
def KPNormalizedFlatAdjacentSquareStatement : Prop :=
  Function.Injective ε → IsCovolumeOneAdeleHaar μ →
  IsKPNormalizedIntertwiningFamily D₀ c hOpen hπ hA σ hσ ε μ N →
  ∀ (ω : Z →* ℂˣ) (l : Fin r → ℝ),
  IsKPEisensteinCharacter D₀ c σ ε ω → IsKPEisensteinExponent D₀ c ω l →
  ∀ (i j : Fin r), j.val = i.val + 1 →
  ∀ f ∈ Γ ω, ∀ F : (Fin r → ℂ) → E → ℂ, IsFlatBorelFamily p f F →
  ∀ ν ∈ strip n l, kpWeylParameter (Equiv.swap i j) ν ∈
      strip n (fun k => l ((Equiv.swap i j)⁻¹ k)) →
    N (Equiv.swap i j) (N (Equiv.swap i j) (F ν)) = F ν

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
theorem kpNormalizedFlatAdjacentSquare : KPNormalizedFlatAdjacentSquareStatement
    hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ ε μ N := by
  let : TopologicalSpace E := (D₀).adelicTopology
  intro hε hμ hN ω l hω hl i j hij f hf F hF ν hν hsν
  have hr : 2 ≤ r := by omega
  have hroot (ψ : Z →* ℂˣ) (hψ : IsKPEisensteinCharacter D₀ c σ ε ψ)
      (a b : Fin r) (hab : a ≠ b) :=
    kpWeil_exists_isKPRootPowerHeckeCharacter hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ ε ψ hψ hab
  have hcomm (a b : Fin r) (hab : a ≠ b) :=
    kpWeil_commutatorElement_coroot_pow_eq_one hζ c hc ρ hJ s hs hcoeff hab
  refine hN.flatValue_swapSquare_of_compactFinite hμ hroot hcomm hω hl hν hsν ?_ hf hF
  let w := Equiv.swap i j
  let γ := σ (GroupScheme.GeneralLinear.permGL K w)
  let ω' := kpEisensteinWeylCharacter D₀ c σ hσ w ω
  have hw : IsConjugateCharacter γ ω ω' :=
    (isConjugateCharacter_iff_kpEisensteinWeylCharacter D₀ c σ hσ w ω ω').mpr rfl
  have hw' : IsConjugateCharacter γ ω' ω := by
    apply (isConjugateCharacter_iff_kpEisensteinWeylCharacter D₀ c σ hσ w ω' ω).mpr
    unfold ω'
    rw [← kpEisensteinWeylCharacter_mul, show w * w = 1 from Equiv.swap_mul_self i j,
      kpEisensteinWeylCharacter_one]
  have hω' := IsKPEisensteinCharacter.weyl D₀ c σ hσ hOpen hω w
  have hl' := IsKPEisensteinExponent.weyl D₀ c σ hσ hl w
  obtain ⟨χ, Λ, hχ, hi, hΛ⟩ := exists_kpIntertwiningNormalizationFactors hA (hroot ω hω) hcomm
  obtain ⟨χ', Λ', hχ', hi', hΛ'⟩ := exists_kpIntertwiningNormalizationFactors hA (hroot ω' hω') hcomm
  have hSvN := kpAdelicStoneVonNeumann K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε
  have hcent := kpPowerCenterPreimage_commute_of_hcoeff hζ c hc ρ hJ s hs hcoeff
  obtain ⟨⟨ω₀, hω₀⟩, hS⟩ := hSvN ω hω
  obtain ⟨⟨ω₀', hω₀'⟩, hS'⟩ := hSvN ω' hω'
  obtain ⟨H, hH, -⟩ := exists_isKPLocalMaximalAbelianFamily D₀
  have hcH := kpPowerCenterPreimage_le_kpAdelicLocalProduct D₀ c hH hcent
  have hT := kpAdelicLocalProduct_le_kpAdelicTorusPreimage D₀ H hH.1
  have hcont := continuous_kpRationalExtension D₀ c σ hσ hOpen hπ hζ hcent hω₀ hω.1
  obtain ⟨ξ, hξ⟩ := exists_isKPStarCharacter_of_continuous_rationalExtension
    D₀ c σ hσ hOpen hπ hω₀ hcont hH hcH
  obtain ⟨H', hH', heq⟩ := exists_kpAdelicLocalProduct_weyl D₀ σ hσ w hH
  have hcH' := kpPowerCenterPreimage_le_kpAdelicLocalProduct D₀ c hH' hcent
  have hT' := kpAdelicLocalProduct_le_kpAdelicTorusPreimage D₀ H' hH'.1
  have transport : ∀ B : Subgroup E, B = (Hs H).map (MulAut.conj γ).toMonoidHom →
      ∀ hb : Z ≤ B, ∃ ξ' : B →* ℂˣ, IsKPStarCharacter D₀ c σ B hb ω' ξ' ∧
        ∀ (x : Hs H) (y : B), (y : E) = γ * x * γ⁻¹ → ξ' y = ξ x := by
    rintro B rfl hb
    exact ⟨kpStarWeylCharacter D₀ σ w ξ, IsKPStarCharacter.weyl D₀ σ w c hOpen hξ hw,
      kpStarWeylCharacter_apply_eq D₀ σ w ξ⟩
  obtain ⟨ξ', hξ', htr⟩ := transport _ heq hcH'
  obtain ⟨hQ, ⟨m₀, hm, hminv⟩, -⟩ := hS ω₀ hω₀ H hH hcH hT ξ hξ
  obtain ⟨hQ', ⟨m', hm', hminv'⟩, -⟩ := hS' ω₀' hω₀' H' hH' hcH' hT' ξ' hξ'
  intro g hg hfin
  refine kpStarCommonStripSquare hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ ε μ N
    hε hr hμ hN ω l χ hω hl hχ hi i j hij ?_ H H' hH hH' heq hcH hcH' hT hT' ξ ξ' hξ hξ' htr
    m₀ m' hm hm' hminv hminv' hQ hQ' g hg hfin ?_ ν hν hsν
  · intro u hu η hη
    exact hN.kpNormalizedFlatSection_mem_sections hμ hω' hl' hχ' hi' hΛ' hroot hcomm w hw'
      hu (isFlatBorelFamily_flatBorelFamily p u) hη
  · intro η hη
    exact hN.kpNormalizedFlatSection_mem_sections hμ hω hl hχ hi hΛ hroot hcomm w hw
      hg (isFlatBorelFamily_flatBorelFamily p g) hη

end WeilHilbertSymbol
end Langlands.KazhdanPatterson
