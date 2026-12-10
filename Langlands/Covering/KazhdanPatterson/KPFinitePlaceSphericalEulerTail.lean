import Langlands.Covering.KazhdanPatterson.KPFinitePlaceSphericalEulerIntegral
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceSphericalVector
import Langlands.Covering.KazhdanPatterson.KPFiniteTameNormalization

/-! # The finite spherical tail of the KP intertwining integral -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 1500000

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open Filter _root_.MeasureTheory NumberField IsDedekindDomain KTheory ValuativeRel
open Langlands.GeneralLinear Langlands.Global
open Langlands.Covering.GenuineAutomorphic
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ q : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K q)))
  (ρ : ∀ q : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker →* rootsOfUnity n K)
  (hcoeff : ∀ (q : KTheory.NumberFieldPlace K) (α : TypeARoot ((m + 1) + 1))
    (a b : (placeCompletion K q)ˣ),
    ρ q (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ q a b)⁻¹)
  {J : ∀ q : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin ((m + 1) + 1)) (placeCompletion K q))}
  (hJ : ∀ q ∈ kpNumberFieldTamePlaces (K := K) n,
    J q = integralSpecialLinear ((m + 1) + 1) (kpNumberFieldIntegralRings q))
  (s : ∀ q : KTheory.NumberFieldPlace K, J q →* (steinbergPushoutCocycle (hc q) (ρ q)).Extension)
  (hs : ∀ q (x : J q), (s q x).right = x.val)

set_option hygiene false in
local notation "D₀" =>
  kpNumberFieldAdelicCocycleData (K := K) (n := n) (r := m + 1) hζ c hc ρ (J := J) hJ s hs
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => KTheory.placeCompletion K
local notation "H₀[" G "]" => kpAdelicLocalProduct D₀ G
local notation "W" => Equiv.Perm (Fin (m + 1))
local notation "I(" w ")" => permutationInversions (m + 1) w
set_option quotPrecheck false in
local notation "hA" => (fun b : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (b : Kˣ)).mp b.property))
variable [∀ q, TopologicalSpace ((D₀).localCocycle q).Extension]
  [∀ q, IsTopologicalGroup ((D₀).localCocycle q).Extension]
  (hOpen : ∀ᶠ q in cofinite, IsOpen ((D₀).liftedLevel q : Set ((D₀).localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection ((D₀).localCocycle q)))
  (σ : RationalGL K (m + 1) →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K (m + 1) γ)

variable (H : ∀ q : KTheory.NumberFieldPlace K, Subgroup ((D₀).localCocycle q).Extension)
  (hB : H₀[H] ≤ borelPreimage (kpNumberFieldAdelicProjection D₀))
  (ε : rootsOfUnity n K →* ℂˣ)
  (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (ω' : H₀[H] →* ℂˣ) (l : Fin (m + 1) → ℝ)

private def twistedFiniteRootFactor (ν : Fin (m + 1) → ℂ) (v : Global.FinitePlace K)
    (i j : Fin (m + 1)) : ℂ :=
  let χ := kpRootPowerCharacter (kpNumberFieldLocalBruhatCocycle hζ c hc ρ (Sum.inl v))
    (kpNumberFieldPlacePairing hζ (Sum.inl v)) c n hA
    (kpNumberFieldLocalBruhatCocycle_diagonal hζ c hc ρ hcoeff (Sum.inl v))
    (kpNumberFieldFiniteCenterCharacter hζ c hc ρ hJ s hs hcoeff (kpEisensteinTwist D₀ c ν ω) v)
  kpFiniteSphericalRootFactor v (χ i j)

local notation "rootFactor[" ν "," v "]" =>
  twistedFiniteRootFactor hζ c hc ρ hcoeff hJ s hs ω ν v

section Local

variable (v : Global.FinitePlace K)
variable (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)

local notation "qᵥ" => (Sum.inl v : V)
set_option quotPrecheck false in
local notation "Fᵥ" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "Cᵥ" => kpFinitePlaceLocalCocycle hζ v c hc ρ
local notation "eᵥ" => kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
local notation "Bᵥ" => kpFiniteTameSplitData hζ c hc ρ hJ s hs v hv

set_option maxHeartbeats 1000000 in
/-- The normalized spherical factor of an adelic section has the local Euler
integral of the canonical tame principal series. -/
def KPFinitePlaceSphericalEulerIntegralOfVectorStatement : Prop :=
  letI : MeasurableSpace Fᵥ := borel _
  Function.Injective ε →
  IsKPNormalizedIntegralSplitData (F := Fᵥ) (r := m + 1) (n := n) Cᵥ Bᵥ
    (kpFinitePlace_natCast_ne_zero v) →
  ∀ (hcH : kpPowerCenterPreimage D₀ c ≤ H₀[H]),
  (∀ a : kpPowerCenterPreimage D₀ c, ω' ⟨a, hcH a.property⟩ = ω a) →
  (∀ a, ω ⟨inl (D₀).cocycle a, inl_mem_kpPowerCenterPreimage D₀ c a⟩ = ε a) →
  IsKPLocalMaximalAbelianFamily D₀ H →
  (D₀).liftedLevel qᵥ ⊓ kpLocalTorusPreimage D₀ qᵥ ≤ H qᵥ →
  (∀ a ∈ (D₀).liftedLevel qᵥ ⊓ H qᵥ, ∀ h : H₀[H],
    (h : (D₀).cocycle.Extension) = (D₀).localEmbedding qᵥ a → ω' h = 1) →
  ∀ (Φ : ((D₀).localCocycle qᵥ).Extension → ℂ),
  IsKPNormalizedSphericalVector D₀ hOpen hπ hA σ hσ H hB ω' qᵥ Φ →
  IsKPEisensteinExponent D₀ c ω l →
  ∀ (μ : Measure Fᵥ), IsKPPlaceHaar qᵥ μ →
  ∀ (ν : Fin (m + 1) → ℂ) (w : W) (a x : (D₀).RestrictedLocalCovers),
    projection Cᵥ (eᵥ (a qᵥ))⁻¹ = permutation (m + 1) Fᵥ w →
    a qᵥ ∈ (D₀).liftedLevel qᵥ → x qᵥ ∈ (D₀).liftedLevel qᵥ →
    (∀ p ∈ I(w), l p.2 + (ν p.2).re < l p.1 + (ν p.1).re) →
    let F := kpIntertwiningLocalFactor D₀ hA ν w a x qᵥ Φ
    let μ₀ := Measure.pi fun _ : I(w⁻¹) => μ
    Integrable F μ₀ ∧ (∫ y, F y ∂μ₀) = ∏ p ∈ I(w), rootFactor[ν, v] p.1 p.2

set_option maxHeartbeats 1500000 in
theorem kpFinitePlaceSphericalEulerIntegral_of_isKPNormalizedSphericalVector :
    KPFinitePlaceSphericalEulerIntegralOfVectorStatement hζ c hc ρ hcoeff hJ s hs hOpen hπ σ hσ
      H hB ε ω ω' l v hv := by
  let : MeasurableSpace Fᵥ := borel _
  intro hε hnorm hcH hrestrict hcoeffchar hH hLH htriv Φ hΦ hl μ hμ ν w a x hg ha hx hchamber
  obtain ⟨P, hP, hcenter, _, hPchar⟩ :=
    kpFinitePlaceSphericalCharacter hζ c hc ρ hcoeff hJ s hs v hv H ε hε ω ω'
      hcH hrestrict hcoeffchar hH hLH htriv hnorm
  obtain ⟨f, hf, hf₁, hfΦ⟩ :=
    kpFinitePlaceSphericalVector hζ c hc ρ hJ s hs v hv hOpen hπ σ hA hσ H hB ω' _ P Φ hΦ
      (fun b => kpFinitePlaceCoverEquiv_symm_mem_of_mem_kpTameInducingSubgroup
        hζ c hc ρ hcoeff hJ s hs v hv H hH hLH hnorm
        (show b.val ∈ kpTameInducingSubgroup Cᵥ c by simpa only [hP.1] using b.property)) hPchar
  have heq : (fun y => P.scalarValue (kpFinitePlace_natCast_ne_zero v) f (eᵥ y)) = Φ := funext hfΦ
  simpa only [heq, twistedFiniteRootFactor] using
    kpFinitePlaceSphericalEulerIntegral hζ c hc ρ hcoeff hJ s hs v hv P ω l
    hnorm hP hcenter hl μ hμ ν w a x hg ha hx hchamber f hf hf₁

end Local

private theorem inversionRoot_ne {w : W} (p : I(w)) : p.val.1 ≠ p.val.2 :=
  ((mem_permutationInversions_iff (m + 1) w p.val).mp p.property).1.ne

local notation "rootHecke[" h "]" =>
  kpAdelicPowerHeckeCharacter hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ ε ω h

set_option maxHeartbeats 1000000 in
/-- The complementary local integrals of a flat spherical family are integrable
and have product the product of partial Hecke quotients over the inverted roots.
The convergence bound can be chosen independently of the selected places. -/
def KPFinitePlaceSphericalEulerTailStatement : Prop :=
  letI : ∀ q : Global.FinitePlace K, MeasurableSpace (L (Sum.inl q)) := fun _ => borel _
  Function.Injective ε →
  2 ≤ m + 1 →
  ∀ (hcH : kpPowerCenterPreimage D₀ c ≤ H₀[H]),
  (∀ a : kpPowerCenterPreimage D₀ c, ω' ⟨a, hcH a.property⟩ = ω a) →
  IsKPLocalMaximalAbelianFamily D₀ H →
  ∀ (hω : IsKPEisensteinCharacter D₀ c σ ε ω),
  IsKPEisensteinExponent D₀ c ω l →
  ∀ w : W, ∃ B : ℝ, ∀ (S : Finset V),
  (∀ q ∉ S, q ∈ kpNumberFieldTamePlaces n ∧
    (D₀).liftedLevel q ⊓ kpLocalTorusPreimage D₀ q ≤ H q ∧
    ∀ a ∈ (D₀).liftedLevel q ⊓ H q, ∀ h : H₀[H],
      (h : (D₀).cocycle.Extension) = (D₀).localEmbedding q a → ω' h = 1) →
  ∀ (Φ : ∀ q, ((D₀).localCocycle q).Extension → ℂ),
  (∀ q ∉ S, IsKPNormalizedSphericalVector D₀ hOpen hπ hA σ hσ H hB ω' q (Φ q)) →
  ∀ (μq : ∀ q : Global.FinitePlace K, Measure (L (Sum.inl q))),
  (∀ q, IsKPPlaceHaar (Sum.inl q) (μq q)) →
  ∀ (ν : Fin (m + 1) → ℂ), (∀ p ∈ I(w), B < (n * (ν p.1 - ν p.2)).re) →
  ∀ (a x : (D₀).RestrictedLocalCovers),
    (D₀).coverMap a = (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ →
    (∀ q ∉ S, a q ∈ (D₀).liftedLevel q) → (∀ q ∉ S, x q ∈ (D₀).liftedLevel q) →
    let T := {q : Global.FinitePlace K // q ∉ finitePlacesOf S}
    let F (q : T) := kpIntertwiningLocalFactor D₀ hA ν w a x (.inl q.val) (Φ (.inl q.val))
    let μ₀ (q : T) := Measure.pi fun _ : I(w⁻¹) => μq q.val
    let R := ∏ p : I(w), kpPartialSphericalFactor (rootHecke[hω] (inversionRoot_ne p))
      (finitePlacesOf S) (n * (ν p.val.1 - ν p.val.2))
    (∀ q : T, Integrable (F q) (μ₀ q)) ∧
    HasProd (fun q : T => ∫ y, F q y ∂μ₀ q) R ∧ R ≠ 0

set_option maxHeartbeats 1800000 in
theorem kpFinitePlaceSphericalEulerTail :
    KPFinitePlaceSphericalEulerTailStatement hζ c hc ρ hcoeff hJ s hs hOpen hπ σ hσ
      H hB ε ω ω' l := by
  let : ∀ q : Global.FinitePlace K, MeasurableSpace (L (Sum.inl q)) := fun _ => borel _
  intro hε hr hcH hrestrict hH hω hl w
  choose B hprod using fun p : I(w) =>
    exists_hasProd_kpNumberFieldSphericalRootFactors hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ
      ε ω hω (inversionRoot_ne p)
  let bound (p : I(w)) := max (B p) ((n : ℝ) * (l p.val.2 - l p.val.1))
  obtain ⟨b, hb⟩ := (Set.finite_range bound).bddAbove
  refine ⟨b, ?_⟩
  intro S hS Φ hΦ μq hμq ν hgap a x ha haL hxL T F μ₀ R
  have hbound (p : I(w)) : bound p < (n * (ν p.val.1 - ν p.val.2)).re :=
    lt_of_le_of_lt (hb (Set.mem_range_self p)) (hgap p.val p.property)
  have hchamber (p : Fin (m + 1) × Fin (m + 1)) (hp : p ∈ I(w)) :
      l p.2 + (ν p.2).re < l p.1 + (ν p.1).re := by
    have h := lt_of_le_of_lt (le_max_right (B ⟨p, hp⟩) ((n : ℝ) * (l p.2 - l p.1)))
      (hbound ⟨p, hp⟩)
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.sub_re, zero_mul, sub_zero] at h
    have h' := lt_of_mul_lt_mul_left h (Nat.cast_nonneg n)
    linarith
  have hlocal (q : T) : Integrable (F q) (μ₀ q) ∧
      (∫ y, F q y ∂μ₀ q) = ∏ p ∈ I(w), rootFactor[ν, q.val] p.1 p.2 := by
    let v := q.val
    have hvS : (Sum.inl v : V) ∉ S := fun h => q.property (mem_finitePlacesOf.mpr h)
    obtain ⟨hv, hvLH, hvtriv⟩ := hS (.inl v) hvS
    have hnorm := isKPNormalizedIntegralSplitData_kpFiniteTameSplitData hζ c hc ρ hJ s hs v hv hcoeff hr
    have hg : projection (kpFinitePlaceLocalCocycle hζ v c hc ρ)
        (kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs (a (.inl v)))⁻¹ =
        permutation (m + 1) (HeightOneSpectrum.adicAbv K v).Completion w := by
      rw [← map_inv]
      change (kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs ((a (.inl v))⁻¹)).right = _
      rw [kpFinitePlaceCoverEquiv_right]
      change projection _ ((a (.inl v))⁻¹) = _
      rw [map_inv]
      change ((a (.inl v)).right)⁻¹ = _
      rw [← kpAdelicGLEval_projection_coverMap D₀ a (.inl v), ha, map_inv, hσ, map_inv,
        inv_inv, kpAdelicGLEval_rational_permGL]
    exact kpFinitePlaceSphericalEulerIntegral_of_isKPNormalizedSphericalVector hζ c hc ρ hcoeff hJ s hs
      hOpen hπ σ hσ H hB ε ω ω' l v hv hε hnorm hcH hrestrict hω.2.1 hH hvLH hvtriv _
      (hΦ (.inl v) hvS) hl (μq v) (hμq v) ν w a x hg (haL (.inl v) hvS) (hxL (.inl v) hvS) hchamber
  let r (p : I(w)) := kpPartialSphericalFactor (rootHecke[hω] (inversionRoot_ne p))
    (finitePlacesOf S) (n * (ν p.val.1 - ν p.val.2))
  have hrprod (p : I(w)) : HasProd (fun q : T => rootFactor[ν, q.val] p.val.1 p.val.2) (r p) ∧
      r p ≠ 0 :=
    hprod p (finitePlacesOf S) ν (lt_of_le_of_lt (le_max_left _ _) (hbound p))
  have hall : HasProd (fun q : T => ∏ p : I(w), rootFactor[ν, q.val] p.val.1 p.val.2) R :=
    hasProd_prod (fun p _ => (hrprod p).1)
  refine ⟨fun q => (hlocal q).1, hall.congr_fun (fun q => ?_), Finset.prod_ne_zero_iff.mpr ?_⟩
  · exact (hlocal q).2.trans (Finset.prod_coe_sort (I(w))
      (fun p => rootFactor[ν, q.val] p.1 p.2)).symm
  · exact fun p _ => (hrprod p).2

end Langlands.KazhdanPatterson.WeilHilbertSymbol
