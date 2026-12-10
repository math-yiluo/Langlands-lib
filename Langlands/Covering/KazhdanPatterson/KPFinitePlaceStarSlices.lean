import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueLocalFactorizationProof
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceCenterRoots

/-! # Scalar realization of finite-place slices of a star section -/

noncomputable section

set_option autoImplicit false
set_option hygiene false

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open Filter Function KTheory NumberField IsDedekindDomain
open GlobalClassFieldTheory.Reciprocity
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.KazhdanPatterson
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ q : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K q)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K q)))
  (ρ : ∀ q : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K q)).ker →* rootsOfUnity n K)
  {J : ∀ q : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K q))}
  (hJ : ∀ q ∈ kpNumberFieldTamePlaces (K := K) n,
    J q = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings q))
  (s : ∀ q : KTheory.NumberFieldPlace K, J q →* (steinbergPushoutCocycle (hc q) (ρ q)).Extension)
  (hs : ∀ q (x : J q), (s q x).right = x.val)
  (hcoeff : ∀ (q : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1))
    (a b : (placeCompletion K q)ˣ),
    ρ q (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ q a b)⁻¹)
  (v : Langlands.Global.FinitePlace K)

set_option quotPrecheck false
local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "Cᵥ" => kpFinitePlaceLocalCocycle hζ v c hc ρ
local notation "Φ" => kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
local notation "jᵥ" => kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs
local notation "E" => NormalizedTwoCocycle.Extension (D₀).cocycle
local notation "p" => kpNumberFieldAdelicProjection D₀
local notation "Z" => kpPowerCenterPreimage D₀ c
local notation "hA" => (fun b : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (b : Kˣ)).mp b.property))
local notation "hn" => kpFinitePlace_natCast_ne_zero (n := n) v

variable [∀ q, TopologicalSpace ((D₀).localCocycle q).Extension]
  [∀ q, IsTopologicalGroup ((D₀).localCocycle q).Extension]
  (hOpen : ∀ᶠ q in cofinite, IsOpen ((D₀).liftedLevel q : Set ((D₀).localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection ((D₀).localCocycle q)))
  {σ : RationalGL K r →* E} (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ)
  {ε : rootsOfUnity n K →* ℂˣ} (hε : Injective ε)
  {ω : Z →* ℂˣ} (hω : IsKPEisensteinCharacter D₀ c σ ε ω)
  {H : ∀ q, Subgroup ((D₀).localCocycle q).Extension} (hH : IsKPLocalMaximalAbelianFamily D₀ H)
  {hZ : Z ≤ kpAdelicLocalProduct D₀ H} {ξ : kpAdelicLocalProduct D₀ H →* ℂˣ}
  (hξ : IsKPStarCharacter D₀ c σ (kpAdelicLocalProduct D₀ H) hZ ω ξ)
  (Dv : LocalSplitData (projection Cᵥ))
  (hDv : @IsHomeomorph _ _ _ Dv.topology Φ)

local notation "Hs" => kpAdelicLocalProduct D₀ H
local notation "hB" => (kpAdelicLocalProduct_le_kpAdelicTorusPreimage D₀ H hH.1).trans
  (kpAdelicTorusPreimage_le_borelPreimage D₀)
local notation "U" => kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ
local notation "εv" => kpFinitePlaceCoefficientCharacter hζ v ε hε
local notation "I" => borelInducedFunctions p U Hs hB ξ

include hOpen hω hξ hDv in
/-- The inducing datum of the finite-place scalar slices, obtained by transporting the star group
and restricting its character along the local embedding. -/
def kpFinitePlaceStarSliceCharacter : KPPrincipalSeriesCharacter Cᵥ Dv εv := by
  letI : TopologicalSpace (Cᵥ).Extension := Dv.topology
  have hΦs : @Continuous _ _ Dv.topology _ (Φ).symm :=
    (Φ).toEquiv.continuous_symm_iff.mpr hDv.isOpenMap
  let hΦT := mem_kpLocalTorusPreimage_iff_kpFinitePlaceCoverEquiv hζ c hc ρ hJ s hs v
  exact starPrincipalSeriesCharacter hH hΦT hOpen hΦs ξ hξ.1
    (starCharacter_localEmbedding_inl hζ c hc ρ hJ s hs v hε hω hξ)

local notation "P" => kpFinitePlaceStarSliceCharacter hζ c hc ρ hJ s hs v hOpen hε hω hH hξ Dv hDv

include hcoeff in
/-- The finite-place principal-series datum has the restricted adelic central character,
and each slice of a star-induced section is a scalar vector of that principal series. -/
def KPFinitePlaceStarSlicesStatement : Prop :=
  letI : TopologicalSpace E := (D₀).adelicTopology
  (P).centralCharacter = kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hcoeff hJ s hs v ω ∧
  ∀ (F : E → ℂ), F ∈ I → ∀ g : E,
    letI := Dv.topology
    ∃ f : ((P).principalSeries hn).obj, (P).scalarValue hn f = fun y => F (jᵥ y * g)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
theorem kpFinitePlaceStarSlices :
    KPFinitePlaceStarSlicesStatement hζ c hc ρ hJ s hs hcoeff v hOpen hπ hσ hε hω hH hξ Dv hDv := by
  let : TopologicalSpace (Cᵥ).Extension := Dv.topology
  let : TopologicalSpace E := (D₀).adelicTopology
  let : IsTopologicalGroup (Cᵥ).Extension := Dv.isTopologicalGroup
  let : IsTopologicalGroup E := (D₀).adelic_isTopologicalGroup hOpen
  let : NonarchimedeanGroup (GeneralLinear r (HeightOneSpectrum.adicAbv K v).Completion) :=
    LocalFieldTopology.generalLinear_nonarchimedean _ r
  let : NonarchimedeanGroup (Cᵥ).Extension := Dv.nonarchimedeanGroup
  constructor
  · apply MonoidHom.ext
    intro z
    exact hξ.2.1 (kpFinitePlaceAdelicCenterToPowerCenter hζ c hc ρ hcoeff hJ s hs v z)
  · intro F hF g
    obtain ⟨-, -, hlevel, htorus, hradical⟩ := hF
    have hΦs : Continuous (Φ).symm := (Φ).toEquiv.continuous_symm_iff.mpr hDv.isOpenMap
    have hj : Continuous jᵥ := ((D₀).continuous_localEmbedding hOpen (.inl v)).comp hΦs
    let e : (Cᵥ).Extension → E := fun k => g⁻¹ * jᵥ k * g
    have he : Continuous e := (continuous_const.mul hj).mul continuous_const
    have hne : e 1 = 1 := by simp [e]
    have hN : e ⁻¹' {y | AdelicGL.infinite K r (p y) = 1 → ∀ x, F (x * y) = F x} ∈
        nhds (1 : (Cᵥ).Extension) :=
      he.continuousAt.preimage_mem_nhds (hne ▸ hlevel)
    obtain ⟨L, hL⟩ := NonarchimedeanGroup.is_nonarchimedean _ hN
    refine (P).exists_scalarValue_eq_of_rank hn (fun y => F (jᵥ y * g)) ?_ ?_ L ?_
    · intro u hu y
      rw [map_mul, mul_assoc]
      exact apply_localEmbedding_mul_of_mem_kpLocalLiftedUnipotent D₀ hA (U).lift (U).isUnipotentLift
        hradical (.inl v)
        (kpFinitePlaceCoverEquiv_symm_mem_kpLocalLiftedUnipotent hζ c hc ρ hJ s hs v Dv hu) _
    · intro a y
      have hlocal : (Φ).symm a.val.val ∈ H (.inl v) := a.property
      have ha := localEmbedding_mem_kpAdelicLocalProduct D₀ H _ hlocal
      rw [map_mul, mul_assoc, kpBorelHalfModulus_eq_borelHalfModulus hζ c hc ρ hJ s hs v Dv a.val
        (hB ha), mul_comm (borelHalfModulus p ⟨jᵥ a.val.val, hB ha⟩ : ℂ)]
      exact htorus ⟨jᵥ a.val.val, ha⟩ _
    · intro k y
      rw [map_mul, mul_assoc]
      have hjk : AdelicGL.infinite K r (p (jᵥ k)) = 1 :=
        infinite_kpNumberFieldAdelicProjection_localEmbedding D₀ v ((Φ).symm k)
      have hk : AdelicGL.infinite K r (p (e k)) = 1 := by
        simp only [e, map_mul, map_inv, hjk, mul_one, inv_mul_cancel]
      have heq : F ((jᵥ y * g) * e k) = F (jᵥ y * g) := hL k.property hk _
      simpa only [e, mul_assoc, mul_inv_cancel_left] using heq

end Langlands.KazhdanPatterson.WeilHilbertSymbol
