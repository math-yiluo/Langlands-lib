import Langlands.Automorphic.GeneralLinearCuspidalDatumProfileCosetCount
import Langlands.Automorphic.GeneralLinearCuspidalDatumHeightRegularity
import Langlands.Automorphic.GeneralLinearCuspidalDatumWavePacket

/-! # Finitely many rational cosets meet a compact band of projected heights -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
  AdelicGroupPoints AdelicBlockEisensteinGeometry GeneralLinearGroupPoints
  GeneralLinearStandardFamily RepresentationGrowth LeftCosetSpace

variable (F : Type) [Field F] [NumberField F] {n k : ℕ} (d : Fin k → ℕ)
  (hd : ∑ j, (d j + 1) = n)

local notation "GLG" => groupScheme (Fin n) (CommRingCat.of F)
local notation "p" => StandardParabolicFamily.p (family F n) (blockIndex F n (cuspidalDatumShape d hd))
local notation "A" => AdelicGroupPoints F GLG
local notation "A₁" => normOneSubgroup F GLG
local notation "Γ₀" => rationalSubgroup F GLG

private local instance bandFinitenessGLAffine : IsAffine (GLG).X.left :=
  isAffine_groupScheme (Fin n) _
private local instance bandFinitenessGLFiniteType : LocallyOfFiniteType (GLG).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin n)).smooth
  inferInstance

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- **Finiteness of the rational cosets in a band.** For a norm-one adelic point `g` and a
compact set `E` of projected block heights, only finitely many rational cosets `c` of the block
parabolic satisfy `pr H(c g) ∈ E`. -/
def CuspidalDatumBandFinitenessStatement : Prop :=
  0 < n → ∀ E : Set (Fin k → ℝ), IsCompact E → ∀ g : A, g ∈ A₁ →
    {c : EisensteinConstantTerm.AmbientCosets Γ₀ (rationalImage F p) |
      cuspidalDatumCentreProjection d
        (cuspidalDatumHeight d hd (adelicHomeomorph F n ((c.out : Γ₀).val * g))) ∈ E}.Finite

theorem cuspidalDatumBandFiniteness : CuspidalDatumBandFinitenessStatement F d hd := by
  classical
  intro hn E hE g hg
  let rho := MatrixRepresentation.standard (Fin n) (CommRingCat.of F)
  have hrho : IsClosedSubgroup rho := by
    change IsClosedImmersion (𝟙 (GLG).X.left)
    infer_instance
  obtain ⟨B, D, e, -, -, -, -, hBE, hcount⟩ :=
    cuspidalDatumProfileCosetCount d hd rho hn hrho E hE
  have hlt : nonnegativePeriodization (rationalImage F p) Γ₀ (B.indicator fun _ => 1) g ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hcount g)
  refine (ENNReal.finite_const_le_of_tsum_ne_top hlt one_ne_zero).subset ?_
  intro c hc
  have hmem : (c.out : Γ₀).val * g ∈ B :=
    hBE ⟨_, mul_mem (rationalSubgroup_le_normOneSubgroup F GLG c.out.property) hg⟩ hc
  change 1 ≤ B.indicator (fun _ => (1 : ℝ≥0∞)) ((c.out : Γ₀).val * g)
  rw [indicator_of_mem hmem]

open Langlands.Global.AdelicBlockParabolic Langlands.Global.AdelicBlockDeterminantCharacter in
/-- The projected height is invariant under left multiplication by rational points of the block
parabolic (product formula). -/
theorem cuspidalDatumCentreProjection_height_rational_mul
    (q : (cuspidalDatumShape d hd).parabolic F) (x : AdelicGL F n) :
    cuspidalDatumCentreProjection d
        (cuspidalDatumHeight d hd (AdelicGL.rational F n q.val * x)) =
      cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd x) := by
  have h := cuspidalDatumHeight_parabolic_mul d hd
    (AdelicBlockParabolic.rational F (cuspidalDatumShape d hd) q) x
  have h0 : parabolicHeight d hd (AdelicBlockParabolic.rational F (cuspidalDatumShape d hd) q) =
      0 := by
    funext j
    simp only [parabolicHeight, leviProjection_rational, Pi.zero_apply]
    change Real.log ((determinantNorm F _ (AdelicGL.rational F _ _) : ℝ≥0) : ℝ) = 0
    rw [determinantNorm_rational]
    simp
  change cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd
    ((AdelicBlockParabolic.rational F (cuspidalDatumShape d hd) q).val * x)) = _
  rw [h, h0, zero_add]

open RankinSelbergGlobal.Unfolding in
/-- **Finiteness of the rational cosets in a band, on adelic matrices.** For a norm-one adelic
matrix `g` and a compact set `E` of projected block heights, only finitely many cosets
`c ∈ P(F) \ GL_n(F)` satisfy `pr H(c g) ∈ E`. -/
theorem finite_cosets_cuspidalDatumCentreProjection (hn : 0 < n) {E : Set (Fin k → ℝ)}
    (hE : IsCompact E) (g : AdelicGL F n) (hg : (adelicHomeomorph F n).symm g ∈ A₁) :
    {c : Quotient (QuotientGroup.rightRel ((cuspidalDatumShape d hd).parabolic F)) |
      cuspidalDatumCentreProjection d
        (cuspidalDatumHeight d hd (AdelicGL.rational F n (Quotient.out c) * g)) ∈ E}.Finite := by
  classical
  have hS := cuspidalDatumBandFiniteness F d hd hn E hE _ hg
  have hcosets : (rationalImage F p).subgroupOf Γ₀ =
      parabolicRationalSubgroup F p := by
    rw [rationalImage_eq_map, parabolicRationalSubgroup]
  let χ : EisensteinConstantTerm.AmbientCosets Γ₀ (rationalImage F p) ≃
      Quotient (QuotientGroup.rightRel ((cuspidalDatumShape d hd).parabolic F)) :=
    Quotient.congr (rationalSubgroupEquiv F n).toEquiv fun a b => by
      rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply, hcosets,
        mem_parabolicRationalSubgroup_blockIndex_iff (cuspidalDatumShape d hd)]
      simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, map_mul, map_inv]
  have hval (z : Γ₀) : AdelicGL.rational F n (rationalSubgroupEquiv F n z) * g =
      adelicHomeomorph F n (z.val * (adelicHomeomorph F n).symm g) := by
    rw [adelicEquiv_rationalSubgroupEquiv, map_mul, ContinuousMulEquiv.apply_symm_apply]
    rfl
  refine (hS.image χ).subset ?_
  intro c' hc'
  refine ⟨χ.symm c', ?_, χ.apply_symm_apply c'⟩
  set c := χ.symm c' with hc
  have hχc : χ c = Quotient.mk _ (rationalSubgroupEquiv F n (Quotient.out c)) := by
    conv_lhs => rw [← Quotient.out_eq c]
    rfl
  have hrel : Quotient.out c' * (rationalSubgroupEquiv F n (Quotient.out c))⁻¹ ∈
      (cuspidalDatumShape d hd).parabolic F := by
    have h1 : χ c = c' := χ.apply_symm_apply c'
    rw [hχc] at h1
    have h2 := Quotient.exact (h1.trans (Quotient.out_eq c').symm)
    exact (QuotientGroup.rightRel_apply).mp h2
  have hout : Quotient.out c' = (⟨_, hrel⟩ : (cuspidalDatumShape d hd).parabolic F).val *
      rationalSubgroupEquiv F n (Quotient.out c) := by
    simp only [inv_mul_cancel_right]
  change cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd
    (adelicHomeomorph F n ((Quotient.out c : Γ₀).val * (adelicHomeomorph F n).symm g))) ∈ E
  rw [← hval]
  have hc'E : cuspidalDatumCentreProjection d
      (cuspidalDatumHeight d hd (AdelicGL.rational F n (Quotient.out c') * g)) ∈ E := hc'
  rw [hout, map_mul, mul_assoc, cuspidalDatumCentreProjection_height_rational_mul] at hc'E
  exact hc'E

/-- The increment of the projected height under a fixed right translation is bounded: it is left
invariant under the block parabolic and continuous on the compact standard maximal compact
subgroup. -/
theorem exists_bound_cuspidalDatumHeightShift (a : AdelicGL F n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : AdelicGL F n, ‖cuspidalDatumHeightShift d hd a g‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((PrimitiveAdelicHeight.isCompact_standardCompact F n).image
    (continuous_cuspidalDatumHeightShift d hd a)).isBounded.exists_norm_le
  refine ⟨max C 0, le_max_right _ _, fun g => ?_⟩
  obtain ⟨q, k', rfl⟩ :=
    AdelicBlockScalarSections.exists_parabolic_mul_standardCompact F (cuspidalDatumShape d hd) g
  rw [cuspidalDatumHeightShift_parabolic_mul]
  exact (hC _ ⟨k'.val, k'.property, rfl⟩).trans (le_max_left _ _)

end Langlands.Automorphic.DiscreteHeckeIsolation
