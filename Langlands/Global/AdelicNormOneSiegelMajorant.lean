import Langlands.Analysis.ContinuousMajorant
import Langlands.Global.AdelicNormOneSiegelDominatedIntegrability
import Langlands.Global.AdelicFiniteVolumeProof
import Langlands.Automorphic.OperatorDeterminantSliceMeasure

/-! # A common square-integrable majorant for norm-one Siegel estimates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry MeasureTheory Topology Set
open scoped CategoryTheory.MonObj NNReal ENNReal Pointwise

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  AdelicSiegelFactors LeftCosetSpace Langlands.Analysis

private theorem isOpen_translateRelation {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (Γ : Subgroup H) {U : Set H} (hu : IsOpen U) :
    IsOpen {p : LeftCosetSpace Γ × LeftCosetSpace Γ | ∃ u ∈ U, rightTranslate Γ u p.1 = p.2} := by
  have ho := (isOpenQuotientMap_mk Γ).isOpenMap
  have hi := (ho.prodMap ho) {p : H × H | p.1⁻¹ * p.2 ∈ U}
    (hu.preimage (continuous_fst.inv.mul continuous_snd))
  convert hi using 1
  ext ⟨x,y⟩
  obtain ⟨a,rfl⟩ := mk_surjective Γ x
  constructor
  · rintro ⟨u,hu',he⟩
    change rightTranslate Γ u (mk Γ a) = y at he
    subst y
    exact ⟨(a,a*u), show a⁻¹ * (a*u) ∈ U by simpa using hu', rfl⟩
  · rintro ⟨⟨b,c⟩,h,hbc⟩
    change (mk Γ b,mk Γ c) = (mk Γ a,y) at hbc
    obtain ⟨hb,hc⟩ := Prod.mk.inj hbc
    refine ⟨b⁻¹*c,h,?_⟩
    change rightTranslate Γ _ (mk Γ a) = y
    rw [← hb,rightTranslate_mk,mul_inv_cancel_left,hc]

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "Γ" => rationalNormOneSubgroup F G
local notation "Y" => NormOneRationalQuotient F G
local notation "vol" => normOneRationalQuotientHaarMeasure F G

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem extend_normOne (b : Y → ℝ≥0∞) (hb : Measurable b) :
    ∃ f : A → ℝ≥0∞, Measurable f ∧
      (∀ q ∈ rationalSubgroup F G, ∀ x : A, f (q*x) = f x) ∧
      ∀ x : H, f x.val = b (mk Γ x) := by
  classical
  let S : Set A := H
  let f := fun x : A => if h : x ∈ S then b (mk Γ ⟨x,h⟩) else 0
  have hf (x : H) : f x.val = b (mk Γ x) := dite_eq_left x.property
  refine ⟨f, (hb.comp (measurable_mk Γ)).dite (measurable_const (a := (0 : ℝ≥0∞)))
    (isClosed_normOneSubgroup F G).measurableSet, ?_, hf⟩
  intro q hq x
  have hq' := rationalSubgroup_le_normOneSubgroup F G hq
  by_cases hx : x ∈ S
  · have hγ : (⟨q,hq'⟩ : H) ∈ Γ := by
      obtain ⟨a,ha⟩ := hq
      exact ⟨a,Subtype.ext ha⟩
    change f ((⟨q,hq'⟩ * (⟨x,hx⟩ : H) : H).val) = f (⟨x,hx⟩ : H).val
    rw [hf,hf,mk_subgroup_mul Γ ⟨_,hγ⟩]
  · have hqx : q*x ∉ S := fun h => hx (by change x ∈ H; simpa only [inv_mul_cancel_left] using (H).mul_mem ((H).inv_mem hq') h)
    simp only [f, dite_eq_right hqx, dite_eq_right hx]

variable {N : ℕ} (rho : MatrixRepresentation G (Fin N))

/-- Norm-one Siegel bounds for a function over the rational quotient, uniformly
in every fibre. The constant may vary with the chart and the exponent. -/
def HasFibreSiegelDecay {X : Type*} (p : X → Y) (f : X → ℂ) : Prop :=
  ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
    (ν : cocharacterLattice T) (T₀ : CommGroupScheme (Spec (CommRingCat.of F)))
    (j : T₀ ⟶ T), IsSiegelAlgebraicSetup F G T i ν T₀ j →
  ∀ (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
    (t : ℝ≥0ˣ) (Ω : Set A), IsCompact Ω → ∀ d : ℕ,
  ∃ B : ℝ, 0 < B ∧ ∀ a (x : H), IsSiegelPoint F G T i ν T₀ j C t Ω a x.val →
    ∀ z, p z = mk Γ x → ‖f z‖ ≤ B * Real.sqrt
      (siegelModulus F G T i ν T₀ j a / adelicLogHeight F G rho x.val ^ d)

private theorem sqrt_div_compare {a b L : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hL : 1 ≤ L)
    (hab : a ≤ L * b) (d : ℕ) (w : ℝ) :
    Real.sqrt (w / b ^ d) ≤ Real.sqrt (L ^ d) * Real.sqrt (w / a ^ d) := by
  have ha' : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb' : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hL' : 0 < L := lt_of_lt_of_le zero_lt_one hL
  by_cases hw : 0 ≤ w
  · rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), mul_comm (L ^ d), mul_assoc,
      ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha'.le hab d) hw
  · rw [Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hw) (by positivity))]
    positivity

private theorem normalized_sq {a B w : ℝ} (ha : 0 ≤ a) (hB : 0 < B) (h : a ≤ B * Real.sqrt w) :
    ENNReal.ofReal ((a / B)^2) ≤ ENNReal.ofReal w := by
  have h' := pow_le_pow_left₀ (div_nonneg ha hB.le)
    ((div_le_iff₀ hB).mpr (by rwa [mul_comm])) 2
  refine (ENNReal.ofReal_le_ofReal h').trans ?_
  by_cases hw : 0 ≤ w
  · rw [Real.sq_sqrt hw]
  · simp only [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hw), ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, ENNReal.ofReal_zero, zero_le]

omit [IsAffineHom G.X.hom] in
private theorem quotient_majorant (hG : IsConnectedReductive G) {U : Set H} (ho : IsOpen U)
    (hu : (1 : H) ∈ U) (b : Y → ℝ≥0∞)
    (hi : ∫⁻ y, localSupremum (fun y z => ∃ u ∈ U, rightTranslate Γ u y = z) b y ∂vol < ∞) :
    ∃ g : Y → ℝ, Continuous g ∧ Integrable (fun y => g y ^ 2) vol ∧
      ∀ y, 1 ≤ g y ∧ b y ≤ ENNReal.ofReal (g y ^ 2) := by
  let := isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F G hG
  let : (vol).IsOpenPosMeasure := isOpenPosMeasure_discreteQuotientMeasure Γ
    (isDiscrete_rationalNormOneSubgroup F G) Measure.haar
  let := Langlands.QuotientIntegration.leftQuotient_t2Space Γ Subgroup.isClosed_of_discreteTopology
  let := Langlands.QuotientIntegration.leftQuotient_locallyCompactSpace Γ
  let := (isOpenQuotientMap_mk Γ).secondCountableTopology
  exact exists_continuous_square_integrable_majorant vol (isOpen_translateRelation Γ ho)
    (fun y => ⟨1,hu,rightTranslate_one Γ y⟩) b hi

private theorem height_translate (V : Set H) (hV : IsCompact V) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x : A, ∀ u ∈ V,
      adelicLogHeight F G rho x ≤ L * adelicLogHeight F G rho (x*u.val) := by
  obtain ⟨K,hK,hk⟩ := exists_adelicLogHeight_mul_le_add rho
  obtain ⟨B,hB⟩ := hV.bddAbove_image
    ((continuous_adelicLogHeight rho).comp (continuous_subtype_val.inv :
      Continuous (fun u : H => u.val⁻¹))).continuousOn
  refine ⟨max B 0 + K + 1, le_add_of_nonneg_left (by positivity), fun x u hu => ?_⟩
  have hb : adelicLogHeight F G rho u.val⁻¹ ≤ max B 0 :=
    (hB (mem_image_of_mem _ hu)).trans (le_max_left _ _)
  have ht := hk (x*u.val) u.val⁻¹
  rw [mul_inv_cancel_right] at ht
  have hx := one_le_adelicLogHeight rho (x*u.val)
  have hB0 := le_max_right B (0 : ℝ)
  nlinarith

/-- A single continuous square-integrable function bounds every function with
fibrewise Siegel decay, up to an individual multiplicative constant. -/
theorem exists_fibreSiegelMajorant (hG : IsConnectedReductive G) (hrho : IsClosedSubgroup rho)
    {X : Type*} (p : X → Y) :
    ∃ g : Y → ℝ, Continuous g ∧ Integrable (fun y => g y ^ 2) vol ∧ (∀ y, 1 ≤ g y) ∧
      ∀ f : X → ℂ, HasFibreSiegelDecay rho p f → ∃ B : ℝ, 0 < B ∧ ∀ z, ‖f z‖ ≤ B * g (p z) := by
  obtain ⟨T,i,ν,T₀,j,hset,C,t,Ω,d,hΩ,hint⟩ := normOneSiegelDecayIntegrability F G hG rho hrho
  obtain ⟨V,hV,hV1⟩ := exists_compact_mem_nhds (1 : H)
  let U := interior V
  have hu : (1 : H) ∈ U := mem_interior_iff_mem_nhds.mpr hV1
  let R := fun y z : Y => ∃ u ∈ U, rightTranslate Γ u y = z
  let W := fun a (x : H) => siegelModulus F G T i ν T₀ j a / adelicLogHeight F G rho x.val ^ d
  let P := fun b : Y → ℝ≥0∞ => ∀ a (x : H), IsSiegelPoint F G T i ν T₀ j C t Ω a x.val →
    ∀ u ∈ U, b (mk Γ (x*u)) ≤ ENNReal.ofReal (W a x)
  let b := fun y => ⨆ c : Y → ℝ≥0∞, ⨆ (_ : P c), c y
  have hi : ∫⁻ y, localSupremum R b y ∂vol < ∞ := by
    obtain ⟨k,hk,hki,hke⟩ := extend_normOne (localSupremum R b)
      (measurable_localSupremum (isOpen_translateRelation Γ isOpen_interior) b)
    have he (y : Y) : k (Quotient.out y : H).val = localSupremum R b y := by
      rw [hke, show mk Γ (Quotient.out y) = y from Quotient.out_eq y]
    simp_rw [← he]
    refine hint k hk hki ?_
    intro a x hx hx'
    let y : H := ⟨x,hx'⟩
    change k y.val ≤ ENNReal.ofReal (W a y)
    rw [hke]
    refine iSup₂_le fun z hz => ?_
    obtain ⟨u,hu',rfl⟩ := hz
    exact iSup₂_le fun c hc => hc a y hx u hu'
  obtain ⟨g,hg,hg',hb⟩ := quotient_majorant hG isOpen_interior hu b hi
  refine ⟨g,hg,hg',fun y => (hb y).1,fun f hf => ?_⟩
  obtain ⟨L,hL,ht⟩ := height_translate rho V hV
  obtain ⟨B,hB,hf'⟩ := hf T i ν T₀ j hset C t (Ω * (Subtype.val '' V))
    (hΩ.mul (hV.image continuous_subtype_val)) d
  let M := B * Real.sqrt (L ^ d)
  have hM : 0 < M := by
    have : 0 < L := zero_lt_one.trans_le hL
    unfold M
    positivity
  let c := fun y => ⨆ z, ⨆ (_ : p z = y), ENNReal.ofReal ((‖f z‖ / M)^2)
  have hc : P c := by
    intro a x hx u hu'
    have hv : u ∈ V := interior_subset hu'
    have hxu : IsSiegelPoint F G T i ν T₀ j C t (Ω * (Subtype.val '' V)) a (x*u).val := by
      obtain ⟨s,hs,n,hn,m,hm,ha,k,hk,w,hw,he⟩ := hx
      refine ⟨s,hs,n,hn,m,hm,ha,k,hk,w*u.val,mul_mem_mul hw (mem_image_of_mem _ hv),?_⟩
      rw [Subgroup.coe_mul,he,mul_assoc]
    refine iSup₂_le fun z hz => normalized_sq (norm_nonneg _) hM ?_
    refine (hf' a (x*u) hxu z hz).trans ?_
    unfold M W
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (sqrt_div_compare (one_le_adelicLogHeight rho x.val)
      (one_le_adelicLogHeight rho (x*u).val) hL (ht x.val u hv) d _) hB.le
  refine ⟨M,hM,fun z => ?_⟩
  have hz : ENNReal.ofReal ((‖f z‖ / M)^2) ≤ ENNReal.ofReal (g (p z) ^ 2) := by
    refine le_trans ?_ (hb (p z)).2
    exact le_iSup_of_le c (le_iSup_of_le hc (le_iSup_of_le z (le_iSup_of_le rfl le_rfl)))
  have hsq := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hz
  rw [mul_comm, ← div_le_iff₀ hM]
  exact le_of_sq_le_sq hsq (zero_le_one.trans (hb _).1)

end Langlands.Global
