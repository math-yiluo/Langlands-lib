import Langlands.Covering.KazhdanPatterson.KPStarInverseTransferProof

/-! # Uniform rational-torus support of a family of star sections -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Set NumberField Langlands.Global Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic
open scoped Classical _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (NormalizedTwoCocycle.Extension.projection (D.localCocycle v)))
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology

local notation "p" => kpNumberFieldAdelicProjection D
local notation "T" => kpAdelicTorusPreimage D
local notation "S" => kpRationalPowerCenterSubgroup D c σ
local notation "P" => kpPowerCenterPreimage D c
local notation "Z" => kpCoefficientSubgroup D

set_option maxHeartbeats 850000 in
include hOpen hπ hσ in
/-- The nonvanishing rational translates of a family with the same star character and a common
right level lie in finitely many classes, uniformly over the parameter set. -/
theorem finite_kpRationalStarTorus_support_of_uniform_level
    {H : ∀ v, Subgroup (D.localCocycle v).Extension}
    {ω₀ : S →* ℂˣ} {ω' : kpAdelicLocalProduct D H →* ℂˣ}
    (d : IsKPTorusStoneVonNeumannDatum p T S (kpAdelicLocalProduct D H) P Z ω₀ ω')
    {B : Type*} (Ω : Set B) (E : D.cocycle.Extension → B → ℂ)
    (hleft : ∀ ν ∈ Ω, ∀ (h : kpAdelicLocalProduct D H) (g : D.cocycle.Extension),
      E ((h : D.cocycle.Extension) * g) ν =
        kpSectionFactor p (kpAdelicLocalProduct D H)
          (d.H_le.trans (kpAdelicTorusPreimage_le_borelPreimage D)) ω' h * E g ν)
    (hright : ∀ᶠ y in 𝓝 (1 : D.cocycle.Extension), AdelicGL.infinite K r (p y) = 1 →
      ∀ ν ∈ Ω, ∀ g, E (g * y) ν = E g ν)
    (x : D.cocycle.Extension) :
    {q : (Fin r → Kˣ) ⧸ kpRationalStarTorus D σ H | ∃ ν ∈ Ω,
      E (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) * x) ν ≠ 0}.Finite := by
  let := D.adelic_isTopologicalGroup hOpen
  let Hs := kpAdelicLocalProduct D H
  let Q := (Fin r → Kˣ) ⧸ kpRationalStarTorus D σ H
  let hTB := kpAdelicTorusPreimage_le_borelPreimage D
  let lift : (Fin r → Kˣ) →* T :=
    (σ.comp (GroupScheme.GeneralLinear.diagonalMatrixUnits K)).codRestrict T
      (rational_mem_kpAdelicTorusPreimage D σ hσ)
  let φ (ν : B) : T → ℂ := kpSectionTorusSlice p T hTB (fun g => E g ν) x
  have hφ (ν : B) (hν : ν ∈ Ω) (h : Hs) (t : T) :
      φ ν (⟨h, d.H_le h.2⟩ * t) = (ω' h : ℂ) * φ ν t := by
    change kpSectionTorusSlice p T hTB _ _ (⟨h, d.H_le h.2⟩ * t) = _
    unfold φ
    rw [kpSectionTorusSlice_apply, kpSectionTorusSlice_apply,
      borelHalfModulus_subgroup_mul p T hTB ⟨h, d.H_le h.2⟩ t]
    simp only [Subgroup.coe_mul, mul_assoc, hleft ν hν h, kpSectionFactor_apply]
    have hδ : (borelHalfModulus p ⟨h, hTB (d.H_le h.2)⟩ : ℂ) ≠ 0 := Units.ne_zero _
    field_simp
  have hconj : Tendsto (fun u : T => x⁻¹ * (u : D.cocycle.Extension) * x) (𝓝 1) (𝓝 1) := by
    have h := ((continuous_const.mul continuous_subtype_val).mul continuous_const :
      Continuous (fun u : T => x⁻¹ * (u : D.cocycle.Extension) * x)).tendsto (1 : T)
    change Tendsto (fun u : T => x⁻¹ * (u : D.cocycle.Extension) * x)
      (𝓝 1) (𝓝 (x⁻¹ * ((1 : T) : D.cocycle.Extension) * x)) at h
    simpa only [OneMemClass.coe_one, mul_one, inv_mul_cancel] using h
  have hp := kpNumberFieldAdelicProjection_continuous D hOpen hπ
  have hre : ∀ᶠ u : T in 𝓝 (1 : T), AdelicGL.infinite K r (p u) = 1 →
      ∀ ν ∈ Ω, ∀ t : T, φ ν (t * u) = φ ν t := by
    filter_upwards [hconj.eventually hright, eventually_borelHalfModulus_eq_one hp le_rfl hTB]
      with u hu hδ hinf ν hν t
    have hi : AdelicGL.infinite K r (p (x⁻¹ * (u : D.cocycle.Extension) * x)) = 1 := by
      simp only [map_mul, map_inv, hinf, mul_one, inv_mul_cancel]
    have he := hu hi ν hν ((t : D.cocycle.Extension) * x)
    have hh : (t : D.cocycle.Extension) * x * (x⁻¹ * (u : D.cocycle.Extension) * x) =
        ((t * u : T) : D.cocycle.Extension) * x := by simp only [Subgroup.coe_mul]; group
    rw [hh] at he
    unfold φ
    rw [kpSectionTorusSlice_apply, kpSectionTorusSlice_apply, borelHalfModulus_subgroup_mul p T hTB t u,
      hδ hinf, Units.val_one, mul_one, he]
  obtain ⟨W, hW, hWφ⟩ := Filter.eventually_iff_exists_mem.mp hre
  obtain ⟨F, hF⟩ := d.exists_finset_of_rightInvariant W hW
  let j (q : Q) : T ⧸ Hs.subgroupOf T := QuotientGroup.mk (lift q.out)⁻¹
  have hj : Function.Injective j := by
    intro q q' h
    have hm := QuotientGroup.eq.mp h
    change ((((lift q.out)⁻¹)⁻¹ * (lift q'.out)⁻¹ : T) : D.cocycle.Extension) ∈ Hs at hm
    have hmem : q.out / q'.out ∈ kpRationalStarTorus D σ H := by
      change ((lift (q.out / q'.out) : T) : D.cocycle.Extension) ∈ Hs
      rw [map_div, div_eq_mul_inv]
      simpa only [inv_inv] using hm
    simpa only [QuotientGroup.out_eq'] using QuotientGroup.eq_iff_div_mem.mpr hmem
  refine Set.Finite.of_finite_image ((F.finite_toSet.image (fun y : T =>
    (QuotientGroup.mk y⁻¹ : T ⧸ Hs.subgroupOf T))).subset ?_) hj.injOn
  rintro _ ⟨q, ⟨ν, hν, hq⟩, rfl⟩
  have hn : φ ν (lift q.out) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (Units.ne_zero _)) hq
  obtain ⟨y, hy, h⟩ := hF (φ ν) (hφ ν hν) (fun u hu hi t => hWφ u hu hi ν hν t) _ hn
  refine ⟨y, hy, (QuotientGroup.eq.mpr ?_).symm⟩
  change ((((lift q.out)⁻¹)⁻¹ * y⁻¹ : T) : D.cocycle.Extension) ∈ Hs
  simpa only [inv_inv] using h

end Langlands.KazhdanPatterson
