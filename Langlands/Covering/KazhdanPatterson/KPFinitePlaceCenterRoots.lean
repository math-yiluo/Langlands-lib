import Langlands.Covering.KazhdanPatterson.KPExceptionalLocalComponentProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationRootPowerCoroot
import Langlands.Covering.KazhdanPatterson.KPTameCanonicalExtension

/-! # Finite-place central characters and their root powers -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open NumberField IsDedekindDomain Langlands.Global KTheory
open GlobalClassFieldTheory.Reciprocity
open Matrix (SpecialLinearGroup)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (sectionMap)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot (r + 1))
    (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (v : Langlands.Global.FinitePlace K)

set_option quotPrecheck false in
local notation "Fᵥ" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "Cᵥ" => kpFinitePlaceLocalCocycle hζ v c hc ρ
local notation "Hᵥ" => kpFinitePlaceHilbertPairing hζ v
local notation "jᵥ" => kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs

include hcoeff in
/-- The diagonal cocycle in local Bruhat coordinates with coefficients in the roots of unity of
the completion. -/
theorem kpFinitePlaceLocalCocycle_diagonal (t u : Fin r → Fᵥˣ) :
    Cᵥ (diagonalUnits t, diagonalUnits u) = torusPairing Hᵥ c t u := by
  have hskew (a b : Fᵥˣ) : Hᵥ⁻¹ a b * Hᵥ⁻¹ b a = 1 := by
    change (Hᵥ a b)⁻¹ * (Hᵥ b a)⁻¹ = 1
    rw [kpFinitePlaceHilbertPairing_swap hζ v a b, inv_inv, inv_mul_cancel]
  exact steinbergKPCocycle_diagonal (F := Fᵥ) (hc (.inl v)) (kpFinitePlaceKernelCharacter hζ v ρ)
    n (kpFinitePlace_natCast_ne_zero v) (kpFinitePlace_rootsOfUnity_pow v) Hᵥ c
    (fun k => kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff (TypeARoot.simple k)) hskew t u

private theorem kpFinitePlaceHilbertPairing_radical (a : Fᵥˣ) :
    (∀ b, Hᵥ a b = 1) ↔ ∃ b : Fᵥˣ, b ^ n = a := by
  refine (forall_congr' fun b => ?_).trans (kpNumberFieldPlacePairing_radical_inl hζ v a)
  rw [kpNumberFieldPlacePairing_finite hζ v a b]
  exact map_eq_one_iff _ (kpFinitePlaceCoefficientEquiv hζ v).injective

include hcoeff in
/-- Insertion at `v` maps the center of the local covered torus into the adelic
power-center preimage. -/
def kpFinitePlaceAdelicCenterToPowerCenter :
    Subgroup.center (leviPreimage (singletons r) Cᵥ) →* kpPowerCenterPreimage D₀ c := by
  classical
  let T := leviPreimage (singletons r) Cᵥ
  refine ((jᵥ).comp (T.subtype.comp (Subgroup.center T).subtype)).codRestrict _ fun z => ?_
  let t := torusUnits Cᵥ z.val
  have ht : t ∈ torusRadical Hᵥ c :=
    (mem_center_leviPreimage_iff Cᵥ Hᵥ c
      (kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v) z.val).mp z.property
  have ht' : t ∈ torusScalarPowerSubgroup c n r :=
    (torusRadical_eq_scalarPowerSubgroup Hᵥ c n (kpFinitePlaceHilbertPairing_swap hζ v)
      (kpFinitePlace_rootsOfUnity_pow v) (kpFinitePlaceHilbertPairing_radical hζ v)) ▸ ht
  let e := kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
  let y := e.symm z.val.val
  have hy : (e y).right = y.right := kpFinitePlaceCoverEquiv_right hζ v c hc ρ hJ s hs y
  have hz : z.val.val.right = diagonalUnits t := by
    have h := torusDiagonal_torusUnits Cᵥ z.val
    rw [torusDiagonal_eq_diagonalUnits] at h
    exact h.symm
  have hyr : y.right = diagonalUnits t :=
    hy.symm.trans ((congrArg NormalizedTwoCocycle.Extension.right
      (e.apply_symm_apply z.val.val)).trans hz)
  change kpNumberFieldAdelicProjection D₀ ((D₀).localEmbedding (.inl v) y) ∈
    kpPowerCenterImage K r n c
  rw [kpNumberFieldAdelicProjection_localEmbedding_diagonalUnits D₀ (.inl v) y t hyr]
  let f : Fᵥˣ →* Ideles K := kpPlaceIdeleInclusion (.inl v)
  refine ⟨fun i => f (t i), ?_, rfl⟩
  obtain ⟨δ, ⟨b, hb⟩, h⟩ := ht'
  refine ⟨f δ, ⟨f b, ?_⟩, fun i => ?_⟩
  · change b ^ n = δ ^ ((r : ℤ) - 1 + 2 * r * c) at hb
    change (f b) ^ n = (f δ) ^ ((r : ℤ) - 1 + 2 * r * c)
    rw [← map_pow, hb, map_zpow]
  · obtain ⟨a, ha⟩ := h i
    change a ^ n = t i / δ at ha
    refine ⟨f a, ?_⟩
    change (f a) ^ n = f (t i) / f δ
    rw [← map_pow, ha, map_div]

include hcoeff in
/-- Restriction of the adelic inducing character to the center of the finite-place torus in
local Kazhdan–Patterson coordinates. -/
def kpFinitePlaceAdelicCenterCharacter (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) :
    Subgroup.center (leviPreimage (singletons r) Cᵥ) →* ℂˣ := by
  exact MonoidHom.comp ω (kpFinitePlaceAdelicCenterToPowerCenter hζ c hc ρ hcoeff hJ s hs v)

local notation "hdiagᵥ" => kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v

/-- The root power of the restricted character evaluates the adelic inducing character on
the power coroot of the idele supported at the finite place. -/
def KPFinitePlaceCenterRootsStatement (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) : Prop := by
  let χ := kpRootPowerCharacter Cᵥ Hᵥ c n (kpFinitePlace_rootsOfUnity_pow v) hdiagᵥ
    (kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hcoeff hJ s hs v ω)
  exact ∀ (i j : Fin r) (hij : i ≠ j) (a : Fᵥˣ),
    χ i j a = ω (kpAdelicPowerCoroot D₀ c hij (kpPlaceIdeleInclusion (.inl v) a))

/-- The local root power evaluates the restricted adelic character on the inserted power coroot. -/
theorem kpFinitePlaceAdelicCenterCharacter_rootPower (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) :
    KPFinitePlaceCenterRootsStatement hζ c hc ρ hcoeff hJ s hs v ω := by
  intro i j hij a
  have hA (b : rootsOfUnity n K) : b ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (b : Kˣ)).mp b.property)
  apply congrArg ω
  apply Subtype.ext
  change jᵥ (sectionMap Cᵥ (diagonalUnits (kpRootDiagonal i j a ^ n))) =
    kpAdelicCorootLift D₀ hij (kpPlaceIdeleInclusion (.inl v) a ^ n)
  exact (kpFinitePlaceAdelicEmbedding_kpRootDiagonal_pow hζ c hc ρ hJ s hs v hdiagᵥ hA hij a).trans
    (kpRootPowerLift_eq_kpAdelicCorootLift hζ c hc ρ hJ s hs hcoeff hij
      (kpPlaceIdeleInclusion (.inl v) a))

/-- Both coefficient conventions on the finite-place cover give the same root character. -/
theorem kpFinitePlaceAdelicCenterCharacter_rootPower_eq (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)
    {i j : Fin r} (hij : i ≠ j) :
    kpRootPowerCharacter Cᵥ Hᵥ c n (kpFinitePlace_rootsOfUnity_pow v) hdiagᵥ
        (kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hcoeff hJ s hs v ω) i j =
      kpRootPowerCharacter (kpNumberFieldLocalBruhatCocycle hζ c hc ρ (.inl v))
        (kpNumberFieldPlacePairing hζ (.inl v)) c n
        (fun b => Subtype.ext ((mem_rootsOfUnity n (b : Kˣ)).mp b.property))
        (kpNumberFieldLocalBruhatCocycle_diagonal hζ c hc ρ hcoeff (.inl v))
        (kpNumberFieldFiniteCenterCharacter hζ c hc ρ hJ s hs hcoeff ω v) i j := by
  apply MonoidHom.ext
  intro a
  refine (kpFinitePlaceAdelicCenterCharacter_rootPower hζ c hc ρ hcoeff hJ s hs v ω i j hij a).trans ?_
  change ω (kpAdelicPowerCoroot D₀ c hij (kpPlaceIdeleInclusion (.inl v) a)) =
    ω (kpNumberFieldLocalPowerCoroot hζ c hc ρ hJ s hs hcoeff (.inl v) hij a)
  apply congrArg ω
  exact Subtype.ext (kpAdelicPowerCoroot_placeIdeleInclusion hζ c hc ρ hJ s hs hcoeff (.inl v) hij a)

end Langlands.KazhdanPatterson.WeilHilbertSymbol
