import Langlands.Representation.RealReductive.EllipticCartanConnectedFormulaExtension
import Langlands.Representation.RealReductive.FiniteIndexInternalSumTrace
import Langlands.Representation.RealReductive.FullSliceLocalTraceCovariance
import Langlands.Representation.RealReductive.IdentityComponentLocalTraceComparison
import Langlands.Representation.RealReductive.IrreducibleAdmissibleCharactersProof
import Langlands.Representation.RealReductive.RegularCharacterTranslation

/-! # Elliptic Cartan expansion from a local trace density -/

noncomputable section

open MeasureTheory Langlands.Archimedean

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] connectedComponentNormal

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (hI : R.IsInnerType) {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {P : Finset (𝔥 →ₗ[ℝ] ℂ)}
  (hconn : R.IsConnectedRealPoints) (hell : R.IsEllipticCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P)

local notation "H" => Subgroup.connectedComponentOfOne R.zeroGroup
local notation "R₀" => R.zeroReductive hI
local notation "S" => RealReductiveGroup.identityComponent R₀
local notation "𝔱" => identityComponentCartan R₀ (R.zeroCartanSubalgebra hI 𝔥)
local notation "Btilde" => R.rhoCover 𝔥 P
local notation "Btilde₀" => rhoCoverOnIdentityComponent R 𝔥 P
local notation "ZB" => R.cartanCentralSubgroup 𝔥
local notation "W" => R.cartanWeylGroup 𝔥
local notation "proj" => R.rhoCoverProjection 𝔥 P
local notation "projH" => rhoCoverProjectionToIdentityComponent (R := R) (𝔥 := 𝔥) (P := P)
local notation "point" => zeroGroupIdentityComponentPoint R hI
local notation "den" => R.weylDenominator 𝔥 P
local notation "reg" => R.rhoCoverRegularSet 𝔥 P
local notation "alt" => rhoCoverWeylAlternantOnIdentityComponent hconn hell hP
local notation "liftZ" => rhoCoverCentralLift hI P

/-- Multiply a density on the identity component of `⁰G` by the Weyl denominator
on the part of the ρ-cover projecting to that component. -/
def identityComponentCartanDensityNumerator (θ : H → ℂ) (x : Btilde₀) : ℂ :=
  den x.1 * θ (projH x)

local notation "num" => identityComponentCartanDensityNumerator (𝔥 := 𝔥) (P := P)

set_option maxHeartbeats 1000000 in
/-- The compact Cartan formula for a local trace density extends to a Weyl alternant
on regular lifts above `B ∩ (⁰G)⁰`. -/
theorem exists_identityComponentCartanAlternant_of_localTraceDensity
    {σ : HilbertRepresentation.{v, w} H} {ν : Measure (S).zeroGroup} [ν.IsHaarMeasure]
    {θ : H → ℂ} (hθ : IsLocalRegularTraceDensity (R := S) σ (1 : (S).splitComponent →* ℂˣ) ν θ)
    (ω : ZB →* ℂˣ)
    (hω : ∀ (z : ZB) (hz : liftZ z ∈ Btilde₀) (y : σ.Space),
      σ.action (projH ⟨liftZ z, hz⟩) y = (ω z : ℂ) • y)
    {lam : 𝔱 →ₗ[ℝ] ℂ} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : (S).IsPositiveSystem 𝔱 Δ)
    (hformula : (S).IsCompactCartanCharacterFormula 𝔱 lam Δ (θ ∘ Subtype.val)) :
    ∃ (η : Btilde₀ →* ℂˣ) (c : ℂ), Continuous η ∧
      η ⟨rhoCoverSign R 𝔥 P, rhoCoverSign_mem_rhoCoverOnIdentityComponent⟩ = -1 ∧
      ∀ x : Btilde₀, x.1 ∈ reg → num θ x = c * alt η x := by
  have htop : (S).zeroGroup = ⊤ := R.zeroGroup_identityComponent_zeroReductive hI
  have hs : (S).lieSplitComponent = ⊥ := R.lieSplitComponent_identityComponent_zeroReductive hI
  have hconj (n g : H) (hg : (S).IsRegular g) :
      (θ ∘ Subtype.val) (point (n⁻¹ * g * n)) = (θ ∘ Subtype.val) (point g) := by
    change θ (n⁻¹ * g * n) = θ g
    simpa only [inv_inv] using (S).localRegularTraceDensity_conj htop hs hθ n⁻¹ hg
  obtain ⟨η, c, hηc, hηs, hf⟩ :=
    R.exists_identityComponentCartanAlternant_of_compactCartanFormula hI hconn hell hP hΔ hconj hformula
  refine exists_identityComponentCartanAlternant_of_central_covariance hconn hell hP hI
    (f := num θ) ω ?_ η hηc hηs c hf
  intro z hz x hx
  let zH := projH ⟨liftZ z, hz⟩
  have hzH : zH ∈ Subgroup.center H := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp z.2 (g : R.zeroGroup)
  have hxH : (S).IsRegular (projH x) :=
    coe_rhoCoverCompactCartanProjection hI hell.1.1 x ▸
      isRegular_rhoCoverCompactCartanProjection hI hconn hell hP x hx
  have h := (S).localRegularTraceDensity_mul_of_mem_center htop hs hθ zH hzH
    (ω z : ℂ) (hω z hz) hxH
  change den (liftZ z * x.1) * θ (zH * projH x) = (ω z : ℂ) * (den x.1 * θ (projH x))
  rw [weylDenominator_centralLift_mul, h, mul_left_comm]

include hconn hell hP in
set_option maxHeartbeats 900000 in
/-- A compact Cartan formula for a constituent's local trace density yields the ambient
expansion when the sum of its conjugate densities is proportional to the ambient character. -/
theorem exists_weylAlternatingExpansion_of_compactCartan_localTrace_sum
    {δ : HilbertRepresentation.{v, w} G} {χ : R.splitComponent →* ℂˣ} (hχ : Continuous χ)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction δ χ μ Θ)
    (C : Submodule ℂ δ.Space) (hC : IsClosed (C : Set δ.Space))
    (hstab : ∀ g ∈ H, ∀ x ∈ C, (δ.restrict R.zeroGroup).action g x ∈ C)
    {θ : H → ℂ}
    (hθ : IsLocalRegularTraceDensity (R := S)
      ((δ.restrict R.zeroGroup).subrepresentation H C hC hstab) (1 : (S).splitComponent →* ℂˣ)
      ((R.zeroGroupIdentityComponentMeasure μ).comap (S).zeroGroup.subtype) θ)
    (ω : ZB →* ℂˣ)
    (hω : ∀ (z : ZB) y, (δ.restrict R.zeroGroup).action ((z : R.cartanSubgroup 𝔥) :
      R.zeroGroup) y = (ω z : ℂ) • y)
    (c : ℂ) (hc : c ≠ 0)
    (hsum : ∀ (r : R.zeroGroup ⧸ H → R.zeroGroup), (∀ q, QuotientGroup.mk (r q) = q) →
      ∀ x : H, R.IsRegular ((x : R.zeroGroup) : G) →
        normalSubgroupCharacterSum H r θ x = c * Θ (x : R.zeroGroup))
    {lam : 𝔱 →ₗ[ℝ] ℂ} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : (S).IsPositiveSystem 𝔱 Δ)
    (hformula : (S).IsCompactCartanCharacterFormula 𝔱 lam Δ (θ ∘ Subtype.val)) :
    ∃ (η : Btilde →* ℂˣ) (D : ℂ),
      R.IsGenuineRhoCoverCharacter 𝔥 P η ∧ R.IsWeylAlternatingExpansion 𝔥 P Θ η D := by
  classical
  let σ := (δ.restrict R.zeroGroup).subrepresentation H C hC hstab
  let ν := (R.zeroGroupIdentityComponentMeasure μ).comap (S).zeroGroup.subtype
  let : ν.IsHaarMeasure := R.isHaarMeasure_zeroGroupIdentityComponentSlice hI μ
  obtain ⟨η₀, d, hηc, hηs, hlocal⟩ := exists_identityComponentCartanAlternant_of_localTraceDensity
    hI hconn hell hP (ν := ν) hθ ω (fun z _ y => Subtype.ext (hω z y.1)) hΔ hformula
  let Φ := extendIdentityComponentByZero θ
  have hΦ (g : H) : Φ (g : R.zeroGroup) = θ g := extendIdentityComponentByZero_coe _ g
  let iZ : ZB →* R.zeroGroup := (R.cartanSubgroup 𝔥).subtype.comp (ZB).subtype
  choose r hr using R.surjective_cartanNormalizerComponentMap hI hell
  have hreg {x : Btilde} (hx : x ∈ reg) : R.IsRegular ((proj x : R.zeroGroup) : G) :=
    R.isRegular_of_mem_rhoCoverRegularSet hconn hell.1 hP
      (fun _ => R.finrank_cartanRootSpace_eq_one hell.1) hx
  refine exists_weylAlternatingExpansion_of_component_formula hconn hell hP r hr
    (Φ := Φ) (c := c⁻¹) (d := d) ω η₀ hηc hηs ?_ ?_ ?_ ?_
  · intro x hx
    rw [← show (projH x : R.zeroGroup) = proj x.1 from rfl, hΦ]
    exact hlocal x hx
  · intro x hx hrx
    let r₀ (q : R.zeroGroup ⧸ H) : R.zeroGroup := r q
    have hr₀ (q : R.zeroGroup ⧸ H) : QuotientGroup.mk (r₀ q) = q := hr q
    let x₀ : H := projH ⟨x, hx⟩
    have he (q : R.zeroGroup ⧸ H) :
        (proj (rhoCoverWeylMap hconn hell.1 hP (r q : W) x) : R.zeroGroup) =
          ((normalSubgroupConjugation H (r₀ q)).symm x₀ : R.zeroGroup) := by
      rw [normalSubgroupConjugation_symm_coe, rhoCoverWeylMap_mk]
      change (((rhoCoverWeylHom (connectedRealPointsInnerType A G R hconn) hell.1 hP
        (r q) x).1.1 : R.zeroGroup)) = _
      rw [coe_rhoCoverWeylHom, weylConjHom_apply, coe_cartanConj]
      rfl
    have hsum' := hsum r₀ hr₀ x₀ (hreg hrx)
    simp only [normalSubgroupCharacterSum] at hsum'
    simp only [he, hΦ, hsum', inv_mul_cancel_left₀ hc]
    rfl
  · intro z hz x hx hrx
    let zH : H := ⟨iZ z, hz⟩
    let xH : H := projH ⟨x, hx⟩
    have hzH : zH ∈ Subgroup.center H := by
      apply Subgroup.mem_center_iff.mpr
      intro g
      apply Subtype.ext
      exact Subgroup.mem_center_iff.mp z.2 (g : R.zeroGroup)
    have hzσ (y : σ.Space) : σ.action zH y = (ω z : ℂ) • y :=
      Subtype.ext (hω z y.1)
    have hxS : (S).IsRegular xH :=
      ((R₀).isRegular_identityComponent_iff _).mpr ((R.isRegular_zeroReductive_iff hI _).mpr (hreg hrx))
    have h := (S).localRegularTraceDensity_mul_of_mem_center
      (R.zeroGroup_identityComponent_zeroReductive hI)
      (R.lieSplitComponent_identityComponent_zeroReductive hI) hθ zH hzH (ω z : ℂ) hzσ hxS
    change Φ ((zH * xH : H) : R.zeroGroup) = (ω z : ℂ) * Φ (xH : R.zeroGroup)
    rw [hΦ, hΦ]
    exact h
  · intro z x hx
    exact R.regularCharacterFunction_mul_of_mem_center hI hχ hΘ (iZ z)
      (R.mem_center_of_mem_center_zeroGroup hI z.2) (ω z : ℂ) (hω z) (proj x) (hreg hx)

include hconn hell hP in
set_option maxHeartbeats 900000 in
/-- For a finite internal sum with scalar commutant, compact Cartan formulas for local
trace densities of the summands give the ambient expansion. -/
theorem exists_weylAlternatingExpansion_of_compactCartan_localTrace_internalSum
    {δ : HilbertRepresentation.{v, w} G} [Nontrivial δ.Space]
    {χ : R.splitComponent →* ℂˣ} (hχ : Continuous χ)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction δ χ μ Θ)
    (hscalar : HasScalarCommutantLC (δ.restrict R.zeroGroup).action)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (C : ι → Submodule ℂ δ.Space)
    (hC : ∀ j, IsClosed (C j : Set δ.Space)) (hinternal : DirectSum.IsInternal C)
    (hstab : ∀ j g, g ∈ H → ∀ x ∈ C j, (δ.restrict R.zeroGroup).action g x ∈ C j)
    (hformula : ∀ j, ∃ (θ : H → ℂ) (lam : 𝔱 →ₗ[ℝ] ℂ) (Δ : Set (𝔱 →ₗ[ℝ] ℂ)),
      IsLocalRegularTraceDensity (R := S)
        ((δ.restrict R.zeroGroup).subrepresentation H (C j) (hC j) (hstab j))
        (1 : (S).splitComponent →* ℂˣ)
        ((R.zeroGroupIdentityComponentMeasure μ).comap (S).zeroGroup.subtype) θ ∧
      (S).IsPositiveSystem 𝔱 Δ ∧ (S).IsCompactCartanCharacterFormula 𝔱 lam Δ (θ ∘ Subtype.val)) :
    ∃ (η : Btilde →* ℂˣ) (c : ℂ),
      R.IsGenuineRhoCoverCharacter 𝔥 P η ∧ R.IsWeylAlternatingExpansion 𝔥 P Θ η c := by
  let : Finite (R.zeroGroup ⧸ H) := (compactCartanIdentityComponent R₀).2.2.1
  let ρ := δ.restrict R.zeroGroup
  let : Nontrivial ρ.Space := inferInstanceAs (Nontrivial δ.Space)
  obtain ⟨j, c, hc, htrace⟩ := exists_internalSum_conjugateCompressionTraceSum_eq_mul
    ρ.action H C hC hinternal hstab hscalar
  obtain ⟨θ, lam, Δ, hθ, hΔ, hformula'⟩ := hformula j
  have hsum (r : R.zeroGroup ⧸ H → R.zeroGroup) (hr : ∀ q, QuotientGroup.mk (r q) = q) :=
    R.identityComponent_localTrace_sum_of_compressionTraceSum hconn hI hχ hΘ (C j) (hC j)
      (hstab j) (internalSumProjection C hC hinternal j)
      (internalSumProjection_coe C hC hinternal j) θ hθ r c (htrace r hr)
  let iZ : ZB →* R.zeroGroup := (R.cartanSubgroup 𝔥).subtype.comp (ZB).subtype
  have hiZ : Continuous iZ := continuous_subtype_val.comp continuous_subtype_val
  let : Nontrivial ρ.toFrechet.Space := inferInstanceAs (Nontrivial δ.Space)
  obtain ⟨ω, _, hω⟩ := ρ.toFrechet.exists_units_character_of_scalar_commutant hscalar iZ hiZ
    (fun z g => (Subgroup.mem_center_iff.mp z.2 g).symm)
  exact exists_weylAlternatingExpansion_of_compactCartan_localTrace_sum hI hconn hell hP hχ hΘ
    (C j) (hC j) (hstab j) hθ ω hω c hc hsum hΔ hformula'

end Langlands.RealReductive.RealReductiveGroup
