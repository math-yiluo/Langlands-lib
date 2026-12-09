import Langlands.Covering.KazhdanPatterson.KPFinitePlaceCenterRoots
import Langlands.Covering.KazhdanPatterson.KPNumberFieldFiniteTopologies
import Langlands.Covering.KazhdanPatterson.KPMaximalAbelianSphericalFactors
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentStatement

/-! # The finite-place inducing character of an adelic spherical factor -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open NumberField IsDedekindDomain KTheory ValuativeRel Langlands.Global
open GlobalClassFieldTheory.Reciprocity
open Matrix (SpecialLinearGroup)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open scoped Classical

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ q : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K q)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K q)))
  (ρ : ∀ q : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K q)).ker →* rootsOfUnity n K)
  (hcoeff : ∀ (q : NumberFieldPlace K) (α : TypeARoot (r + 1))
    (a b : (placeCompletion K q)ˣ),
    ρ q (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ q a b)⁻¹)
  {J : ∀ q : NumberFieldPlace K,
    Subgroup (SpecialLinearGroup (Fin (r + 1)) (placeCompletion K q))}
  (hJ : ∀ q ∈ kpNumberFieldTamePlaces (K := K) n,
    J q = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings q))
  (s : ∀ q : NumberFieldPlace K, J q →* (steinbergPushoutCocycle (hc q) (ρ q)).Extension)
  (hs : ∀ q (x : J q), (s q x).right = x.val)
  (v : Langlands.Global.FinitePlace K)

set_option quotPrecheck false in
local notation "Fᵥ" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "D₀" =>
  kpNumberFieldAdelicCocycleData (K := K) (n := n) (r := r) hζ c hc ρ (J := J) hJ s hs
local notation "Cᵥ" => kpFinitePlaceLocalCocycle hζ v c hc ρ
local notation "Hᵥ" => kpFinitePlaceHilbertPairing hζ v
local notation "eᵥ" => kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
local notation "jᵥ" => kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs
local notation "Mᵥ" => leviPreimage (singletons r) Cᵥ
local notation "hdiagᵥ" => kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v
local notation "hpowᵥ" => kpFinitePlace_rootsOfUnity_pow v
local notation "hnᵥ" => kpFinitePlace_natCast_ne_zero v

variable (hv : (.inl v : NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)

local notation "Bᵥ" => kpFiniteTameSplitData hζ c hc ρ hJ s hs v hv

/-- In the finite-place cover equivalence, the adelic lifted level corresponds to the
range of the transported local splitting. -/
theorem kpFinitePlaceCoverEquiv_mem_lift_range_iff
    (x : ((D₀).localCocycle (.inl v)).Extension) :
    eᵥ x ∈ (Bᵥ).lift.range ↔ x ∈ (D₀).liftedLevel (.inl v) := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨Subgroup.inclusion (integralSubgroup_le_adelicTameLinearLevel v hv) u, ?_⟩
    exact (eᵥ).injective hu
  · rintro ⟨g, rfl⟩
    have hg : (g : GeneralLinear r _) ∈
        GeneralLinearGroup.integralSubgroup (Fin r) (kpNumberFieldIntegralRings (.inl v)) := by
      simpa [adelicTameLinearLevel, hv] using g.property
    exact ⟨⟨g.val, hg⟩, rfl⟩

include hcoeff in
private theorem kpFinitePlaceCoverEquiv_symm_mem_kpLocalPowerCenterPreimage
    (z : Subgroup.center Mᵥ) :
    (eᵥ).symm z.val.val ∈ kpLocalPowerCenterPreimage D₀ c (.inl v) := by
  let t := torusUnits Cᵥ z.val
  have ht : t ∈ torusRadical Hᵥ c :=
    (mem_center_leviPreimage_iff Cᵥ Hᵥ c hdiagᵥ z.val).mp z.property
  have hrad (a : Fᵥˣ) : (∀ b, Hᵥ a b = 1) ↔ ∃ b : Fᵥˣ, b ^ n = a := by
    refine (forall_congr' fun b => ?_).trans (kpNumberFieldPlacePairing_radical_inl hζ v a)
    rw [kpNumberFieldPlacePairing_finite hζ v a b]
    exact map_eq_one_iff _ (kpFinitePlaceCoefficientEquiv hζ v).injective
  have ht' : t ∈ torusScalarPowerSubgroup c n r :=
    (torusRadical_eq_scalarPowerSubgroup Hᵥ c n (kpFinitePlaceHilbertPairing_swap hζ v)
      hpowᵥ hrad) ▸ ht
  refine ⟨t, ht', ?_⟩
  change diagonalUnits t = ((eᵥ).symm z.val.val).right
  have hz : diagonalUnits t = z.val.val.right := by
    rw [← torusDiagonal_eq_diagonalUnits]
    exact torusDiagonal_torusUnits Cᵥ z.val
  refine hz.trans ?_
  simpa only [MulEquiv.apply_symm_apply] using
    kpFinitePlaceCoverEquiv_right hζ v c hc ρ hJ s hs ((eᵥ).symm z.val.val)

local notation "H₀[" G "]" =>
  kpAdelicLocalProduct (K := K) (n := n) (r := r) (A := rootsOfUnity n K) D₀ G
local notation "hNormᵥ" => IsKPNormalizedIntegralSplitData (F := Fᵥ) (r := r) (n := n) Cᵥ Bᵥ hnᵥ

include hcoeff in
/-- The tame inducing subgroup transports into the given local maximal abelian subgroup
when the latter contains the lifted integral torus. -/
theorem kpFinitePlaceCoverEquiv_symm_mem_of_mem_kpTameInducingSubgroup
    (H : ∀ q : NumberFieldPlace K, Subgroup ((D₀).localCocycle q).Extension)
    (hH : IsKPLocalMaximalAbelianFamily (K := K) (n := n) (r := r)
      (A := rootsOfUnity n K) D₀ H)
    (hLH : (D₀).liftedLevel (.inl v) ⊓ kpLocalTorusPreimage D₀ (.inl v) ≤ H (.inl v))
    (hB : hNormᵥ)
    {x : Mᵥ} (hx : x ∈ kpTameInducingSubgroup Cᵥ c) :
    (eᵥ).symm x.val ∈ H (.inl v) := by
  obtain ⟨z, hz, t, ht, rfl⟩ :=
    exists_mem_center_mul_torusSection Cᵥ Hᵥ c hpowᵥ hdiagᵥ
      (kpFinitePlaceHilbertPairing_swap hζ v) hx
  change (eᵥ).symm (z.val * (torusSection Cᵥ t).val) ∈ H (.inl v)
  rw [map_mul]
  apply (H (.inl v)).mul_mem
  · exact kpLocalPowerCenterPreimage_le_of_isKPLocalMaximalAbelianFamily hζ c hc ρ hJ s hs
      hcoeff hH (.inl v)
      (kpFinitePlaceCoverEquiv_symm_mem_kpLocalPowerCenterPreimage hζ c hc ρ hcoeff hJ s hs v ⟨z, hz⟩)
  · apply hLH
    constructor
    · apply (kpFinitePlaceCoverEquiv_mem_lift_range_iff hζ c hc ρ hJ s hs v hv _).mp
      rw [MulEquiv.apply_symm_apply]
      exact sectionMap_diagonalUnits_mem_range Cᵥ Bᵥ hnᵥ hB ht
    · refine ⟨t, ?_⟩
      change diagonalUnits t = ((eᵥ).symm (torusSection Cᵥ t).val).right
      calc
        diagonalUnits t = (torusSection Cᵥ t).val.right := by
          rw [torusSection_coe]
          rfl
        _ = _ := by
          simpa only [MulEquiv.apply_symm_apply] using
            kpFinitePlaceCoverEquiv_right hζ v c hc ρ hJ s hs ((eᵥ).symm (torusSection Cᵥ t).val)

/-- The restriction of the adelic star character at a tame finite place gives the
canonical local inducing character, with the restricted adelic central character. -/
def KPFinitePlaceSphericalCharacterStatement
    (H : ∀ q : NumberFieldPlace K, Subgroup ((D₀).localCocycle q).Extension)
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (ω' : H₀[H] →* ℂˣ) : Prop :=
  ∀ (hcH : kpPowerCenterPreimage D₀ c ≤ H₀[H]),
    (∀ m : kpPowerCenterPreimage D₀ c, ω' ⟨m, hcH m.property⟩ = ω m) →
    (∀ a, ω ⟨inl (D₀).cocycle a, inl_mem_kpPowerCenterPreimage D₀ c a⟩ = ε a) →
    IsKPLocalMaximalAbelianFamily (K := K) (n := n) (r := r) (A := rootsOfUnity n K) D₀ H →
    (D₀).liftedLevel (.inl v) ⊓ kpLocalTorusPreimage D₀ (.inl v) ≤ H (.inl v) →
    (∀ m ∈ (D₀).liftedLevel (.inl v) ⊓ H (.inl v), ∀ h : H₀[H],
      (h : (D₀).cocycle.Extension) = (D₀).localEmbedding (.inl v) m → ω' h = 1) →
    hNormᵥ →
    ∃ P : KPPrincipalSeriesCharacter Cᵥ Bᵥ (kpFinitePlaceCoefficientCharacter hζ v ε hε),
      P.IsCanonicalTame Cᵥ Bᵥ c ∧
      P.centralCharacter = kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hcoeff hJ s hs v ω ∧
      IsKPUnramifiedCentralCharacter Cᵥ Hᵥ c hpowᵥ hdiagᵥ P.centralCharacter ∧
      ∀ a : P.subgroup, ∃ h : H₀[H],
        (h : (D₀).cocycle.Extension) = jᵥ a.val.val ∧ P.character a = ω' h

set_option maxHeartbeats 1000000 in
/-- The local tame inducing character is obtained by transporting the subgroup and
restricting the adelic character along the insertion. -/
theorem kpFinitePlaceSphericalCharacter
    (H : ∀ q : NumberFieldPlace K, Subgroup ((D₀).localCocycle q).Extension)
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (ω' : H₀[H] →* ℂˣ) :
    KPFinitePlaceSphericalCharacterStatement hζ c hc ρ hcoeff hJ s hs v hv H ε hε ω ω' := by
  intro hcH hrestrict hcoeffchar hH hLH htriv hB
  let Ω := kpTameInducingSubgroup Cᵥ c
  have hmax : GroupTheory.IsMaximalCommutative Ω :=
    isMaximalCommutative_kpTameInducingSubgroup Cᵥ Hᵥ c hdiagᵥ
      (primitiveRoots_finitePlaceCompletion_nonempty hζ v) (Or.inr rfl)
      (natCast_residue_finitePlaceCompletion_ne_zero v hv)
  let eΩ : Ω →* H (.inl v) :=
    ((eᵥ).symm.toMonoidHom.comp ((Mᵥ).subtype.comp Ω.subtype)).codRestrict _
      (fun a => kpFinitePlaceCoverEquiv_symm_mem_of_mem_kpTameInducingSubgroup
        hζ c hc ρ hcoeff hJ s hs v hv H hH hLH hB a.property)
  let iΩ := (kpLocalSubgroupEmbedding D₀ H (.inl v)).comp eΩ
  let χ := ω'.comp iΩ
  have hχ (a : Ω) (ha : a.val.val ∈ (Bᵥ).lift.range) : χ a = 1 := by
    apply htriv (eΩ a) ⟨?_, (eΩ a).property⟩ (iΩ a) rfl
    apply (kpFinitePlaceCoverEquiv_mem_lift_range_iff hζ c hc ρ hJ s hs v hv _).mp
    change eᵥ ((eᵥ).symm a.val.val) ∈ (Bᵥ).lift.range
    rwa [MulEquiv.apply_symm_apply]
  have hcont : letI := (Bᵥ).topology; Continuous χ := by
    let := (Bᵥ).topology
    let := (Bᵥ).isTopologicalGroup
    apply Weil.continuous_of_open_kernel
    let L := (Bᵥ).lift.range.comap ((Mᵥ).subtype.comp Ω.subtype)
    refine Subgroup.isOpen_mono (H₁ := L) (fun a ha => hχ a ha) ?_
    exact (Bᵥ).isOpenEmbedding_lift.isOpen_range.preimage
      (continuous_subtype_val.comp continuous_subtype_val)
  have hcenter (z : Subgroup.center Mᵥ) :
      χ ⟨z.val, hmax.center_le z.property⟩ =
        kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hcoeff hJ s hs v ω z := by
    exact hrestrict (kpFinitePlaceAdelicCenterToPowerCenter hζ c hc ρ hcoeff hJ s hs v z)
  let εᵥ := kpFinitePlaceCoefficientCharacter hζ v ε hε
  have hχcoeff (a : rootsOfUnity n Fᵥ) :
      χ ⟨_, hmax.center_le (leviPreimageCoefficientInclusion_mem_center (singletons r) Cᵥ a)⟩ =
        εᵥ.val a := by
    rw [hcenter ⟨_, leviPreimageCoefficientInclusion_mem_center (singletons r) Cᵥ a⟩]
    let b := (kpFinitePlaceCoefficientEquiv hζ v).symm a
    have hb : (eᵥ).symm (inl Cᵥ a) = inl _ b := by
      apply (eᵥ).injective
      rw [MulEquiv.apply_symm_apply, kpFinitePlaceCoverEquiv_inl]
      exact congrArg (inl Cᵥ) ((kpFinitePlaceCoefficientEquiv hζ v).apply_symm_apply a).symm
    have hj : jᵥ (inl Cᵥ a) = inl (D₀).cocycle b := by
      change (D₀).localEmbedding (.inl v) ((eᵥ).symm (inl Cᵥ a)) = _
      rw [hb, RestrictedProductCocycleData.localEmbedding_inl]
    change ω ⟨jᵥ (inl Cᵥ a), _⟩ = ε b
    exact (congrArg ω (Subtype.ext hj)).trans (hcoeffchar b)
  let P : KPPrincipalSeriesCharacter Cᵥ Bᵥ εᵥ := ⟨Ω, hmax, χ, hcont, hχcoeff⟩
  refine ⟨P, ⟨rfl, hχ⟩, MonoidHom.ext hcenter, ?_, fun a => ⟨iΩ a, rfl, rfl⟩⟩
  intro t ht
  let z := kpTorusPowerSection Cᵥ Hᵥ c n hpowᵥ hdiagᵥ t
  change χ ⟨z.val, hmax.center_le z.property⟩ = 1
  apply hχ
  exact sectionMap_diagonalUnits_mem_range Cᵥ Bᵥ hnᵥ hB
    (fun i => (FML.unitGroup Fᵥ).pow_mem (ht i) n)

end Langlands.KazhdanPatterson.WeilHilbertSymbol
