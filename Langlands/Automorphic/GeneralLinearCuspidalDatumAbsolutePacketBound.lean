import Langlands.Automorphic.GeneralLinearCuspidalDatumAbsolutePeriodization
import Langlands.Automorphic.GeneralLinearCuspidalDatumBandFiniteness
import Langlands.Automorphic.GeneralLinearCuspidalDatumSectionCuspidalProof
import Langlands.Automorphic.GeneralLinearCuspidalDatumPacketGram

/-! # The absolute packet of a section on adelic matrices is square integrable

For a section `φ` of a cuspidal datum and a smooth compactly supported profile `h`, the absolute
packet `g ↦ ∑_c |h(pr H(c g))| |φ(c g)|`, summed over `c ∈ P(F) \ GL_n(F)` on adelic matrices,
has finite square integral over the norm-one rational quotient. It agrees on norm-one points with
the nonnegative periodization of `cuspidalDatumAbsolutePeriodizationSquareIntegrable`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
  AdelicGroupPoints AdelicBlockEisensteinGeometry GeneralLinearGroupPoints
  GeneralLinearStandardFamily RepresentationGrowth LeftCosetSpace

variable {F : Type} [Field F] [NumberField F] {n k : ℕ} (d : Fin k → ℕ)
  (hd : ∑ j, (d j + 1) = n)

local notation "GLG" => groupScheme (Fin n) (CommRingCat.of F)
local notation "p" => StandardParabolicFamily.p (family F n) (blockIndex F n (cuspidalDatumShape d hd))
local notation "A" => AdelicGroupPoints F GLG
local notation "A₁" => normOneSubgroup F GLG
local notation "Γ₀" => rationalSubgroup F GLG
local notation "pr" => cuspidalDatumCentreProjection d
local notation "H" => cuspidalDatumHeight d hd

private local instance absPacketGLAffine : IsAffine (GLG).X.left :=
  isAffine_groupScheme (Fin n) _
private local instance absPacketGLFiniteType : LocallyOfFiniteType (GLG).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin n)).smooth
  inferInstance

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- The absolute packet on adelic matrices. -/
def cuspidalDatumAbsolutePacket (φ : AdelicGL F n → ℂ) (h : (Fin k → ℝ) → ℂ)
    (g : AdelicGL F n) : ℝ≥0∞ :=
  ∑' c : Quotient (QuotientGroup.rightRel ((cuspidalDatumShape d hd).parabolic F)),
    ‖h (pr (H (AdelicGL.rational F n (Quotient.out c) * g)))‖ₑ *
      ‖φ (AdelicGL.rational F n (Quotient.out c) * g)‖ₑ

open RankinSelbergGlobal.Unfolding in
/-- On adelic matrices, the absolute packet is the ambient nonnegative periodization of the
absolute summand, as soon as the summand is invariant under the rational points of the block
parabolic. -/
theorem cuspidalDatumAbsolutePacket_eq_nonnegativePeriodization (φ : AdelicGL F n → ℂ)
    (h : (Fin k → ℝ) → ℂ)
    (hφ : ∀ q ∈ (cuspidalDatumShape d hd).parabolic F, ∀ x : AdelicGL F n,
      φ (AdelicGL.rational F n q * x) = φ x)
    (g : A) :
    cuspidalDatumAbsolutePacket d hd φ h (adelicHomeomorph F n g) =
      nonnegativePeriodization (rationalImage F p) Γ₀
        (fun x => ‖cuspidalDatumProfileSection d hd φ h x‖ₑ) g := by
  classical
  have hcosets : (rationalImage F p).subgroupOf Γ₀ = parabolicRationalSubgroup F p := by
    rw [rationalImage_eq_map, parabolicRationalSubgroup]
  let χ : EisensteinConstantTerm.AmbientCosets Γ₀ (rationalImage F p) ≃
      Quotient (QuotientGroup.rightRel ((cuspidalDatumShape d hd).parabolic F)) :=
    Quotient.congr (rationalSubgroupEquiv F n).toEquiv fun a b => by
      rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply, hcosets,
        mem_parabolicRationalSubgroup_blockIndex_iff (cuspidalDatumShape d hd)]
      simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, map_mul, map_inv]
  unfold cuspidalDatumAbsolutePacket nonnegativePeriodization
  rw [← χ.tsum_eq]
  refine tsum_congr fun c => ?_
  have hχc : χ c = Quotient.mk _ (rationalSubgroupEquiv F n (Quotient.out c)) := by
    conv_lhs => rw [← Quotient.out_eq c]
    rfl
  have hrel : Quotient.out (χ c) * (rationalSubgroupEquiv F n (Quotient.out c))⁻¹ ∈
      (cuspidalDatumShape d hd).parabolic F := by
    have h2 := Quotient.exact ((Quotient.out_eq (χ c)).trans hχc).symm
    exact (QuotientGroup.rightRel_apply).mp h2
  have hout : AdelicGL.rational F n (Quotient.out (χ c)) * adelicHomeomorph F n g =
      AdelicGL.rational F n (Quotient.out (χ c) * (rationalSubgroupEquiv F n (Quotient.out c))⁻¹) *
        adelicHomeomorph F n ((Quotient.out c : Γ₀).val * g) := by
    have hm : adelicHomeomorph F n ((Quotient.out c : Γ₀).val * g) =
        AdelicGL.rational F n (rationalSubgroupEquiv F n (Quotient.out c)) *
          adelicHomeomorph F n g := by
      rw [map_mul, adelicEquiv_rationalSubgroupEquiv]
      rfl
    rw [hm, ← mul_assoc, ← map_mul, inv_mul_cancel_right]
  rw [hout, cuspidalDatumCentreProjection_height_rational_mul F d hd ⟨_, hrel⟩,
    hφ _ hrel]
  change _ = ‖h (pr (H (adelicHomeomorph F n ((Quotient.out c : Γ₀).val * g)))) *
    φ (adelicHomeomorph F n ((Quotient.out c : Γ₀).val * g))‖ₑ
  rw [enorm_mul]

open RankinSelbergGlobal.Unfolding in
/-- Rational points of the block parabolic come from the rational image of the standard
parabolic of the block index. -/
theorem exists_rationalImage_eq_rational (q : RationalGL F n)
    (hq : q ∈ (cuspidalDatumShape d hd).parabolic F) :
    ∃ l ∈ rationalImage F p, adelicHomeomorph F n l = AdelicGL.rational F n q := by
  have hcosets : (rationalImage F p).subgroupOf Γ₀ = parabolicRationalSubgroup F p := by
    rw [rationalImage_eq_map, parabolicRationalSubgroup]
  let c : Γ₀ := (rationalSubgroupEquiv F n).symm q
  have hc : c ∈ parabolicRationalSubgroup F p := by
    rw [mem_parabolicRationalSubgroup_blockIndex_iff (cuspidalDatumShape d hd),
      MulEquiv.apply_symm_apply]
    exact hq
  rw [← hcosets, Subgroup.mem_subgroupOf] at hc
  refine ⟨c.val, hc, ?_⟩
  have h := adelicEquiv_rationalSubgroupEquiv F n c
  rw [MulEquiv.apply_symm_apply] at h
  exact h.symm

/-- Sections of a cuspidal datum are left invariant under the rational points of the block
parabolic. -/
theorem IsCuspidalDatumSection.rational_parabolic_mul [CompactSpace (AdeleQuotient F)]
    (hn : 0 < n) {S : ∀ j, CuspidalOperatorRealization F (d j)}
    (hS : ∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j)) {φ : AdelicGL F n → ℂ}
    (hφ : IsCuspidalDatumSection d hd S φ) (q : RationalGL F n)
    (hq : q ∈ (cuspidalDatumShape d hd).parabolic F) (x : AdelicGL F n) :
    φ (AdelicGL.rational F n q * x) = φ x := by
  obtain ⟨l, hl, hlq⟩ := exists_rationalImage_eq_rational d hd q hq
  have hA := hφ.isAutomorphicOn hn hS (isConnectedReductive_generalLinear F (Fin n)).smoothDimension_spec
  have hinv := (family F n).isLeftInvariantUnder_rationalImage_of_le le_rfl hA.1
  have h := hinv l hl ((adelicHomeomorph F n).symm x)
  simp only [Function.comp_apply, map_mul, ContinuousMulEquiv.apply_symm_apply, hlq] at h
  exact h

/-- **Square integrability of the absolute packet.** For a section `φ` of a cuspidal datum and a
smooth compactly supported profile `h`, the absolute packet has finite square integral over the
norm-one rational quotient. -/
theorem lintegral_cuspidalDatumAbsolutePacket_sq_lt_top [CompactSpace (AdeleQuotient F)]
    (hn : 0 < n) {S : ∀ j, CuspidalOperatorRealization F (d j)}
    (hS : ∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j)) {φ : AdelicGL F n → ℂ}
    (hφ : IsCuspidalDatumSection d hd S φ) {h : (Fin k → ℝ) → ℂ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hs : HasCompactSupport h) :
    ∫⁻ q : NormOneRationalQuotient F GLG,
      cuspidalDatumAbsolutePacket d hd φ h (adelicHomeomorph F n q.out.val) ^ 2
        ∂normOneRationalQuotientHaarMeasure F GLG < ∞ := by
  have hP := cuspidalDatumAbsolutePeriodizationSquareIntegrable d hd hn hS hφ
    hφ.isCuspidalAlong hh hs
  unfold CuspidalDatumAbsolutePeriodizationSquareIntegrable at hP
  have hφP := hφ.rational_parabolic_mul d hd hn hS
  have hfinv : ∀ l ∈ rationalImage F p, ∀ x : A,
      ‖cuspidalDatumProfileSection d hd φ h (l * x)‖ₑ =
        ‖cuspidalDatumProfileSection d hd φ h x‖ₑ := by
    intro l hl' x
    obtain ⟨q, hq, hlq⟩ : ∃ q ∈ (cuspidalDatumShape d hd).parabolic F,
        adelicHomeomorph F n l = AdelicGL.rational F n q := by
      have hcosets : (rationalImage F p).subgroupOf Γ₀ = parabolicRationalSubgroup F p := by
        rw [rationalImage_eq_map, parabolicRationalSubgroup]
      let c' : Γ₀ := ⟨l, rationalImage_le_rationalSubgroup _ hl'⟩
      have hc' : c' ∈ parabolicRationalSubgroup F p := by
        rw [← hcosets, Subgroup.mem_subgroupOf]
        exact hl'
      rw [mem_parabolicRationalSubgroup_blockIndex_iff (cuspidalDatumShape d hd)] at hc'
      refine ⟨_, hc', ?_⟩
      rw [RankinSelbergGlobal.Unfolding.adelicEquiv_rationalSubgroupEquiv]
      rfl
    change ‖h (pr (H (adelicHomeomorph F n (l * x)))) * φ (adelicHomeomorph F n (l * x))‖ₑ =
      ‖h (pr (H (adelicHomeomorph F n x))) * φ (adelicHomeomorph F n x)‖ₑ
    rw [map_mul, hlq, cuspidalDatumCentreProjection_height_rational_mul F d hd ⟨q, hq⟩,
      hφP q hq]
  refine lt_of_eq_of_lt ?_ hP
  refine lintegral_congr fun q => ?_
  rw [cuspidalDatumAbsolutePacket_eq_nonnegativePeriodization d hd φ h hφP q.out.val,
    ← nonnegativePeriodization_parabolic_normOne p _ hfinv q.out]

variable (F) in
/-- **Square integrability of absolute packets (statement).** For `n > 0`, cuspidal realizations
trivial on the split centres, a section `φ` of the cuspidal datum and a smooth compactly supported
profile `h`, the absolute packet `g ↦ ∑_c |h(pr H(c g))| |φ(c g)|` on adelic matrices has finite
square integral over the norm-one rational quotient. -/
def CuspidalDatumAbsolutePacketSquareIntegrableStatement [CompactSpace (AdeleQuotient F)] :
    Prop :=
  0 < n → ∀ (S : ∀ j, CuspidalOperatorRealization F (d j)),
    (∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j)) →
    ∀ (φ : AdelicGL F n → ℂ), IsCuspidalDatumSection d hd S φ →
    ∀ (h : (Fin k → ℝ) → ℂ), ContDiff ℝ (⊤ : ℕ∞) h → HasCompactSupport h →
      ∫⁻ q : NormOneRationalQuotient F GLG,
        cuspidalDatumAbsolutePacket d hd φ h (adelicHomeomorph F n q.out.val) ^ 2
          ∂normOneRationalQuotientHaarMeasure F GLG < ∞

theorem cuspidalDatumAbsolutePacketSquareIntegrable [CompactSpace (AdeleQuotient F)] :
    CuspidalDatumAbsolutePacketSquareIntegrableStatement F d hd :=
  fun hn _ hS _ hφ _ hh hs => lintegral_cuspidalDatumAbsolutePacket_sq_lt_top d hd hn hS hφ hh hs

end Langlands.Automorphic.DiscreteHeckeIsolation
