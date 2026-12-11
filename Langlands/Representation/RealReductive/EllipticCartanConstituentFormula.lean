import Langlands.Representation.RealReductive.EllipticCartanConnectedFormulaExtension
import Langlands.Representation.RealReductive.IrreducibleAdmissibleCharactersProof
import Langlands.Representation.RealReductive.RegularCharacterInnerConjugation

/-! # The Weyl formula of an identity-component constituent -/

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

include hI in
/-- The regular character function is constant on conjugacy classes of regular points. -/
theorem regularCharacterFunction_innerConj_eq (a : R.zeroGroup)
    {π : HilbertRepresentation.{v, w} G} {χ : R.splitComponent →* ℂˣ}
    (hχ : Continuous χ) {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
    {θ : R.zeroGroup → ℂ} (hθ : IsRegularCharacterFunction π χ μ θ)
    (g : R.zeroGroup) (hg : R.IsRegular (g : G)) : θ (a⁻¹ * g * a) = θ g := by
  have hθ' := R.isRegularCharacterFunction_innerConj hI a hθ
  have hae := ae_eq_of_hasTraceOn hI π χ (Units.continuous_val.comp hχ) μ
    (fun f hf => ⟨hθ'.2.1 f hf, hθ'.2.2 f hf⟩) (fun f hf => ⟨hθ.2.1 f hf, hθ.2.2 f hf⟩)
  have hopen : IsOpen {x : R.zeroGroup | R.IsRegular (x : G)} :=
    R.isOpen_regularSet.preimage continuous_subtype_val
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hae) hopen hθ'.1 hθ.1 hg

local notation "H" => Subgroup.connectedComponentOfOne R.zeroGroup
local notation "R₀" => R.zeroReductive hI
local notation "S" => RealReductiveGroup.identityComponent R₀
local notation "𝔱" => identityComponentCartan (R.zeroReductive hI) (R.zeroCartanSubalgebra hI 𝔥)
local notation "Btilde₀" => rhoCoverOnIdentityComponent R 𝔥 P
local notation "ZB" => R.cartanCentralSubgroup 𝔥
local notation "p" => rhoCoverProjectionToIdentityComponent (R := R) (𝔥 := 𝔥) (P := P)
local notation "point" => zeroGroupIdentityComponentPoint R hI
local notation "den" => R.weylDenominator 𝔥 P
local notation "reg" => R.rhoCoverRegularSet 𝔥 P
local notation "alt" => rhoCoverWeylAlternantOnIdentityComponent hconn hell hP
local notation "liftZ" => rhoCoverCentralLift hI P

/-- The numerator on the restricted cover formed from the regular character of a constituent. -/
def identityComponentCartanNumerator (θ : (S).zeroGroup → ℂ) (x : Btilde₀) : ℂ :=
  den x.1 * θ (point (p x))

local notation "num" => identityComponentCartanNumerator (𝔥 := 𝔥) (P := P) hI

set_option maxHeartbeats 1000000 in
/-- A compact Cartan formula for a constituent with a central character gives a subgroup
Weyl alternant on all regular lifts above `B ∩ (⁰G)⁰`. -/
theorem exists_identityComponentCartanAlternant_of_regularCharacter
    {σ : HilbertRepresentation.{v, w} H} {ν : Measure (S).zeroGroup} [ν.IsHaarMeasure]
    {θ : (S).zeroGroup → ℂ} (hθ : IsRegularCharacterFunction σ (1 : (S).splitComponent →* ℂˣ) ν θ)
    (ω : ZB →* ℂˣ)
    (hω : ∀ (z : ZB) (hz : liftZ z ∈ Btilde₀) (y : σ.Space),
      σ.action (p ⟨liftZ z, hz⟩) y = (ω z : ℂ) • y)
    {lam : 𝔱 →ₗ[ℝ] ℂ} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : (S).IsPositiveSystem 𝔱 Δ)
    (hformula : (S).IsCompactCartanCharacterFormula 𝔱 lam Δ θ) :
    ∃ (η : Btilde₀ →* ℂˣ) (c : ℂ), Continuous η ∧
      η ⟨rhoCoverSign R 𝔥 P, rhoCoverSign_mem_rhoCoverOnIdentityComponent⟩ = -1 ∧
      ∀ x : Btilde₀, x.1 ∈ reg → num θ x = c * alt η x := by
  have hS : (S).IsInnerType := Bridge.isInnerType_identityComponent _ (R.zeroReductive_isInnerType hI)
  have hχ : Continuous (1 : (S).splitComponent →* ℂˣ) := by
    change Continuous (fun _ : (S).splitComponent => (1 : ℂˣ))
    exact continuous_const
  have hconj (n g : H) (hg : (S).IsRegular g) : θ (point (n⁻¹ * g * n)) = θ (point g) :=
    (S).regularCharacterFunction_innerConj_eq hS (point n) hχ hθ (point g) hg
  obtain ⟨η, c, hηc, hηs, hf⟩ :=
    R.exists_identityComponentCartanAlternant_of_compactCartanFormula hI hconn hell hP hΔ hconj hformula
  refine exists_identityComponentCartanAlternant_of_central_covariance hconn hell hP hI
    (f := num θ) ω ?_ η hηc hηs c hf
  intro z hz x hx
  let z₀ : Btilde₀ := ⟨liftZ z, hz⟩
  let zS := point (p z₀)
  let xS := point (p x)
  have hzS : (zS : H) ∈ Subgroup.center H := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp z.2 (g : R.zeroGroup)
  have hxS : (S).IsRegular (xS : H) :=
    coe_rhoCoverCompactCartanProjection hI hell.1.1 x ▸
      isRegular_rhoCoverCompactCartanProjection hI hconn hell hP x hx
  have h := (S).regularCharacterFunction_mul_of_mem_center hS hχ hθ zS hzS
    (ω z : ℂ) (hω z hz) xS hxS
  change den (liftZ z * x.1) * θ (zS * xS) = (ω z : ℂ) * (den x.1 * θ xS)
  rw [weylDenominator_centralLift_mul, h, mul_left_comm]

include hconn hell hP in
set_option maxHeartbeats 900000 in
/-- A compact Cartan formula for one constituent gives the ambient Weyl expansion
when its conjugate character sum is a nonzero multiple of the ambient character. -/
theorem exists_weylAlternatingExpansion_of_compactCartan_character_sum
    {δ : HilbertRepresentation.{v, w} G} {χ : R.splitComponent →* ℂˣ} (hχ : Continuous χ)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction δ χ μ Θ)
    (C : Submodule ℂ δ.Space) (hC : IsClosed (C : Set δ.Space))
    (hstab : ∀ g ∈ H, ∀ x ∈ C, (δ.restrict R.zeroGroup).action g x ∈ C)
    {θ : (S).zeroGroup → ℂ}
    (hθ : IsRegularCharacterFunction ((δ.restrict R.zeroGroup).subrepresentation H C hC hstab)
      (1 : (S).splitComponent →* ℂˣ) ((R.zeroGroupIdentityComponentMeasure μ).comap
        (S).zeroGroup.subtype) θ)
    (ω : ZB →* ℂˣ)
    (hω : ∀ (z : ZB) y, (δ.restrict R.zeroGroup).action ((z : R.cartanSubgroup 𝔥) :
      R.zeroGroup) y = (ω z : ℂ) • y)
    (c : ℂ) (hc : c ≠ 0)
    (hsum : ∀ (r : R.zeroGroup ⧸ H → R.zeroGroup), (∀ q, QuotientGroup.mk (r q) = q) →
      ∀ x : H, R.IsRegular ((x : R.zeroGroup) : G) →
        normalSubgroupCharacterSum H r (θ ∘ point) x = c * Θ (x : R.zeroGroup))
    {lam : 𝔱 →ₗ[ℝ] ℂ} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : (S).IsPositiveSystem 𝔱 Δ)
    (hformula : (S).IsCompactCartanCharacterFormula 𝔱 lam Δ θ) :
    ∃ (η : R.rhoCover 𝔥 P →* ℂˣ) (c : ℂ),
      R.IsGenuineRhoCoverCharacter 𝔥 P η ∧ R.IsWeylAlternatingExpansion 𝔥 P Θ η c := by
  let μH := R.zeroGroupIdentityComponentMeasure μ
  let ν := μH.comap (S).zeroGroup.subtype
  let : μH.IsHaarMeasure := R.isHaarMeasure_zeroGroupIdentityComponentMeasure hI μ
  let : ν.IsHaarMeasure := by
    have hopen : IsOpen ((S).zeroGroup : Set H) := by
      rw [R.zeroGroup_identityComponent_zeroReductive hI, Subgroup.coe_top]
      exact isOpen_univ
    let := R.secondCountableTopology_zeroGroup
    exact Measure.IsHaarMeasure.comap (f := (S).zeroGroup.subtype) (mH := inferInstance) μH
      hopen.isOpenEmbedding_subtypeVal
  obtain ⟨η, d, hηc, hηs, hf⟩ := exists_identityComponentCartanAlternant_of_regularCharacter
    hI hconn hell hP (ν := ν) hθ ω (fun z _ y => Subtype.ext (hω z y.1)) hΔ hformula
  exact exists_weylAlternatingExpansion_of_identityComponent_character_sum hconn hell hP hI
    hχ hΘ C hC hstab θ hθ ω hω c hc hsum η hηc hηs d hf

include hconn hell hP in
/-- For an irreducible unitary restriction to `⁰G`, the compact Cartan character formula
of one constituent gives the ambient Weyl expansion. -/
theorem exists_weylAlternatingExpansion_of_compactCartan_constituent
    {δ : HilbertRepresentation.{v, w} G} {χ : R.splitComponent →* ℂˣ} (hχ : Continuous χ)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction δ χ μ Θ)
    (hunit : (δ.restrict R.zeroGroup).IsUnitary) (hirr : (δ.restrict R.zeroGroup).IsIrreducible)
    (C : Submodule ℂ δ.Space) (hC : IsClosed (C : Set δ.Space)) (hne : C ≠ ⊥)
    (hstab : ∀ g ∈ H, ∀ x ∈ C, (δ.restrict R.zeroGroup).action g x ∈ C)
    {θ : (S).zeroGroup → ℂ}
    (hθ : IsRegularCharacterFunction ((δ.restrict R.zeroGroup).subrepresentation H C hC hstab)
      (1 : (S).splitComponent →* ℂˣ) ((R.zeroGroupIdentityComponentMeasure μ).comap
        (S).zeroGroup.subtype) θ)
    {lam : 𝔱 →ₗ[ℝ] ℂ} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : (S).IsPositiveSystem 𝔱 Δ)
    (hformula : (S).IsCompactCartanCharacterFormula 𝔱 lam Δ θ) :
    ∃ (η : R.rhoCover 𝔥 P →* ℂˣ) (c : ℂ),
      R.IsGenuineRhoCoverCharacter 𝔥 P η ∧ R.IsWeylAlternatingExpansion 𝔥 P Θ η c := by
  let iZ : ZB →* R.zeroGroup := (R.cartanSubgroup 𝔥).subtype.comp (ZB).subtype
  obtain ⟨ω, hω⟩ := (δ.restrict R.zeroGroup).exists_circle_character hirr hunit iZ
    (fun z g => (Subgroup.mem_center_iff.mp z.2 g).symm)
  obtain ⟨c, hc, hsum⟩ := R.exists_identityComponent_character_sum
    hconn hI hχ hΘ hunit hirr C hC hne hstab θ hθ
  have hc₀ : c ≠ 0 := by
    rintro rfl
    exact (not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)) (by simpa only [Complex.zero_re] using hc)
  exact exists_weylAlternatingExpansion_of_compactCartan_character_sum hI hconn hell hP hχ hΘ
    C hC hstab hθ (Circle.toUnits.comp ω) hω c hc₀ hsum hΔ hformula

include hconn hell hP in
set_option maxHeartbeats 900000 in
/-- For a representation with scalar commutant whose restriction to the identity
component is a finite internal sum, compact Cartan formulas for the summands give
the Weyl expansion of the ambient character. -/
theorem exists_weylAlternatingExpansion_of_compactCartan_internalSum
    {δ : HilbertRepresentation.{v, w} G} [Nontrivial δ.Space]
    {χ : R.splitComponent →* ℂˣ} (hχ : Continuous χ)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction δ χ μ Θ)
    (hscalar : HasScalarCommutantLC (δ.restrict R.zeroGroup).action)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (C : ι → Submodule ℂ δ.Space)
    (hC : ∀ j, IsClosed (C j : Set δ.Space)) (hinternal : DirectSum.IsInternal C)
    (hstab : ∀ j g, g ∈ H → ∀ x ∈ C j, (δ.restrict R.zeroGroup).action g x ∈ C j)
    (hformula : ∀ j, ∃ (θ : (S).zeroGroup → ℂ) (lam : 𝔱 →ₗ[ℝ] ℂ) (Δ : Set (𝔱 →ₗ[ℝ] ℂ)),
      IsRegularCharacterFunction
        ((δ.restrict R.zeroGroup).subrepresentation H (C j) (hC j) (hstab j))
        (1 : (S).splitComponent →* ℂˣ)
        ((R.zeroGroupIdentityComponentMeasure μ).comap (S).zeroGroup.subtype) θ ∧
      (S).IsPositiveSystem 𝔱 Δ ∧ (S).IsCompactCartanCharacterFormula 𝔱 lam Δ θ) :
    ∃ (η : R.rhoCover 𝔥 P →* ℂˣ) (c : ℂ),
      R.IsGenuineRhoCoverCharacter 𝔥 P η ∧ R.IsWeylAlternatingExpansion 𝔥 P Θ η c := by
  let : Finite (R.zeroGroup ⧸ H) := (compactCartanIdentityComponent R₀).2.2.1
  let ρ := δ.restrict R.zeroGroup
  let : Nontrivial ρ.Space := inferInstanceAs (Nontrivial δ.Space)
  obtain ⟨j, c, hc, htrace⟩ := exists_internalSum_conjugateCompressionTraceSum_eq_mul
    ρ.action H C hC hinternal hstab hscalar
  obtain ⟨θ, lam, Δ, hθ, hΔ, hformula'⟩ := hformula j
  have hsum (r : R.zeroGroup ⧸ H → R.zeroGroup) (hr : ∀ q, QuotientGroup.mk (r q) = q) :=
    R.identityComponent_character_sum_of_compressionTraceSum hconn hI hχ hΘ (C j) (hC j)
      (hstab j) (internalSumProjection C hC hinternal j)
      (internalSumProjection_coe C hC hinternal j) θ hθ r c (htrace r hr)
  let iZ : ZB →* R.zeroGroup := (R.cartanSubgroup 𝔥).subtype.comp (ZB).subtype
  have hiZ : Continuous iZ := continuous_subtype_val.comp continuous_subtype_val
  let : Nontrivial ρ.toFrechet.Space := inferInstanceAs (Nontrivial δ.Space)
  obtain ⟨ω, _, hω⟩ := ρ.toFrechet.exists_units_character_of_scalar_commutant hscalar iZ hiZ
    (fun z g => (Subgroup.mem_center_iff.mp z.2 g).symm)
  exact exists_weylAlternatingExpansion_of_compactCartan_character_sum hI hconn hell hP hχ hΘ
    (C j) (hC j) (hstab j) hθ ω hω c hc hsum hΔ hformula'

end Langlands.RealReductive.RealReductiveGroup
