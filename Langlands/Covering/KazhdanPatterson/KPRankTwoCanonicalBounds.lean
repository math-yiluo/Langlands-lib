import Langlands.Covering.KazhdanPatterson.KPRankTwoCanonicalRows
import Langlands.Covering.KazhdanPatterson.KPRankTwoConvolutionGrowth
import Langlands.Covering.KazhdanPatterson.KPRankTwoDiagonalSquares
import Langlands.Global.AdelicParabolicConvolution

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported ENNReal Pointwise InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
  Langlands.Global.RepresentationGrowth Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {N : ℕ} (rho : MatrixRepresentation G (Fin N))
local notation "Γ" => canonicalRationalSubgroup F G
local notation "Y" => CanonicalQuotient F G
local notation "A" => AdelicGroupPoints F G
local notation "H" => adelicHeight F G rho
local notation "W" => adelicSourceNorm F G rho
local notation "π" => LeftCosetSpace.mk Γ
local notation "dg" => (Measure.haar : Measure A)

/-- The exponent controlling evaluation of the canonical rows can be chosen before the kernel. -/
theorem canonicalRow_uniform_growth (hN : 0 < N) (hr : IsClosedSubgroup rho) :
    ∃ n : ℕ, 0 < n ∧ ∀ f : C_c(A, ℂ), ∃ C : ℝ, ∀ x : A,
      W x ^ (-(n : ℝ)) * ‖canonicalRow hG f (π x)‖ ≤ C := by
  obtain ⟨m, hm⟩ := canonicalSubgroupConjugateGrowth hG rho hN hr
  refine ⟨m+1, Nat.succ_pos _, fun f => ?_⟩
  obtain ⟨v, _, hp, hb⟩ := exists_canonicalConvolutionKernel hG f
  have he (x : A) : canonicalRow hG f (π x) = v x := by
    apply ext_inner_right ℂ
    intro w
    rw [canonicalRow_mk]
    exact (hp x w).2.symm
  obtain ⟨B, hB⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  let L := B * ∫ a, ‖f a‖ ∂dg
  have hL : 0 ≤ L := mul_nonneg ((norm_nonneg _).trans (hB 1)) (integral_nonneg fun _ => norm_nonneg _)
  obtain ⟨C, hC, hM⟩ := hm (tsupport f * (tsupport f)⁻¹) (f.hasCompactSupport.mul f.hasCompactSupport.inv)
  let c := (N : ℝ) ^ (∑ v : NumberField.InfinitePlace F, v.mult)
  refine ⟨Real.sqrt (L * C) * c ^ (m + 1), fun x => ?_⟩
  have hw := adelicSourceNorm_pos F G rho hN x
  have hx := one_le_adelicHeight F G rho hN x
  have hh : ‖v x‖ ≤ Real.sqrt (L * C) * H x ^ (m+1) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hL hC), mul_assoc, ← pow_mul]
    refine (hb x B hB).trans ((mul_le_mul_of_nonneg_left (hM x) hL).trans ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega)) hC) hL
  rw [he, Real.rpow_neg hw.le, Real.rpow_natCast, inv_mul_le_iff₀ (pow_pos hw _)]
  apply hh.trans
  rw [adelicHeight_eq_scalar_mul_sourceNorm, mul_pow]
  exact le_of_eq (by unfold c; ring)

variable {J X : Type} [MeasurableSpace J] [MeasurableSingletonClass J] [Countable J]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {σ : Measure X} [SFinite σ] {κ : ℝ} {φ : J × X → AdelicGroupPoints F G → ℂ}
local notation "R" => rightConvolution F G
local notation "Disc" => discreteSpectrum F G hG

/-- A family of continuous invariant functions giving the projected diagonal for all kernels. -/
def CanonicalSquareExpansion (σ : Measure X) (κ : ℝ) (φ : J × X → A → ℂ) : Prop :=
  0 < κ ∧ (∀ o, Continuous (φ o)) ∧ (∀ o, IsLeftInvariantUnder F G Γ (φ o)) ∧
    ∀ f : C_c(A, ℂ),
      let a := fun j (z : Y × X) => R f (φ (j,z.2)) z.1.out
      (∀ j, Continuous (a j)) ∧ DiagonalSquareExpansion Disc (canonicalRow hG f) σ κ a

variable {hG rho}
local notation "A₁" => normOneSubgroup F G

theorem CanonicalSquareExpansion.convolutionGrowth (h : CanonicalSquareExpansion hG σ κ φ)
    (hN : 0 < N) (hr : IsClosedSubgroup rho) (D : Set A) :
    ConvolutionGrowth rho ((Measure.count : Measure J).prod σ) φ D := by
  let := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  let := canonicalQuotient_t2Space F G centralSplitTorusCharacter hG
  let := canonicalMeasure_isOpenPosMeasure F G centralSplitTorusCharacter hG
  let : IsFiniteMeasure (canonicalMeasure F G) := connectedReductiveQuotientFiniteVolume F G hG _ _
    (isSplitComponent_canonicalRestrictionComponent F G)
  let : SecondCountableTopology Y :=
    TopologicalSpace.Quotient.secondCountableTopology (LeftCosetSpace.isOpenQuotientMap_mk Γ).isOpenMap
  obtain ⟨hκ, hc, hi, ha⟩ := h
  obtain ⟨n, hn, hb⟩ := canonicalRow_uniform_growth hG rho hN hr
  refine ⟨hc, fun o δ hδ => hi o δ (Subgroup.mem_sup_right hδ), n, hn, fun k hk _ => ?_⟩
  let f : C_c(A, ℂ) := ⟨⟨k, hk.1.1⟩, hk.2.1⟩
  let a := fun j (z : Y × X) => R k (φ (j,z.2)) z.1.out
  have he (j : J) (x : X) (y : A) : a j (π y,x) = R k (φ (j,x)) y :=
    out_mk_eq (rightConvolution_isLeftInvariantUnder (h := k) (hi (j,x))) y
  have hcont : ∀ j, Continuous (a j) := (ha f).1
  constructor
  · have hm : Measurable (fun z : J × (X × A₁) => R k (φ (z.1,z.2.1)) z.2.2) := by
      apply measurable_from_prod_countable_right
      intro j
      have hπ : Continuous (π : A → Y) := (LeftCosetSpace.isOpenQuotientMap_mk Γ).continuous
      have ht : Continuous (fun w : X × A₁ => a j (π w.2,w.1)) :=
        (hcont j).comp ((hπ.comp (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst)
      simp_rw [he] at ht
      exact ht.measurable
    exact hm.comp ((measurable_fst.fst).prodMk (measurable_fst.snd.prodMk measurable_snd))
  obtain ⟨C, hC⟩ := hb f
  refine ⟨ENNReal.ofReal κ * ENNReal.ofReal C, by finiteness, fun y => ?_⟩
  have hsq : DiagonalSquareExpansion Disc (canonicalRow hG f) σ κ a := (ha f).2
  have ht := hsq.bound hκ (continuous_canonicalRow hG f) (fun j => (hcont j).measurable)
    (fun j x => (hcont j).comp (continuous_id.prodMk (continuous_const : Continuous fun _ : Y => x))) (π y)
  simp_rw [he] at ht
  refine (mul_le_mul_right ht _).trans ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg (adelicSourceNorm_pos F G rho hN y).le _)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hC y)) _

end Langlands.KazhdanPatterson.RankTwoMoments
