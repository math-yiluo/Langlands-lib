import Langlands.Covering.KazhdanPatterson.KPRankTwoCanonicalRows

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.KazhdanPatterson.RankTwoMoments

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration Langlands.TraceFormula
  Langlands.Analysis.OperatorIdeals
open scoped ComplexConjugate

section Diagonal
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {ν : Measure X}
local notation "E" => Lp ℂ 2 ν

/-- The diagonal of an integral operator, specified using continuous rows in
`L²` and continuous representatives of each of those rows. -/
def HasContinuousDiagonal (T : E →L[ℂ] E) (d : X → ℂ) : Prop :=
  ∃ k : X → E, Continuous k ∧ (∀ v : E, ⇑(T v) =ᵐ[ν] fun x => inner ℂ (k x) v) ∧
    ∀ x, ∃ r : X → ℂ, Continuous r ∧ ⇑(k x) =ᵐ[ν] r ∧ d x = conj (r x)

variable {A B : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} {d e : X → ℂ}

theorem HasContinuousDiagonal.unique [ν.IsOpenPosMeasure]
    (h : HasContinuousDiagonal A d) (h' : HasContinuousDiagonal A e) : d = e := by
  obtain ⟨k,hk,ha,hr⟩ := h
  obtain ⟨l,hl,hb,hs⟩ := h'
  have he : k = l := by
    funext x
    apply ext_inner_right ℂ
    intro v
    exact congrFun ((Continuous.ae_eq_iff_eq ν (hk.inner continuous_const) (hl.inner continuous_const)).mp
      ((ha v).symm.trans (hb v))) x
  subst l
  funext x
  obtain ⟨r,hr,hkr,hdr⟩ := hr x
  obtain ⟨s,hs,hks,hes⟩ := hs x
  rw [hdr, hes, (Continuous.ae_eq_iff_eq ν hr hs).mp (hkr.symm.trans hks)]

theorem HasContinuousDiagonal.add (h : HasContinuousDiagonal A d) (h' : HasContinuousDiagonal B e) :
    HasContinuousDiagonal (A + B) (fun x => d x + e x) := by
  obtain ⟨k,hk,ha,hr⟩ := h
  obtain ⟨l,hl,hb,hs⟩ := h'
  refine ⟨fun x => k x + l x, hk.add hl, fun v => ?_, fun x => ?_⟩
  · simp only [inner_add_left, _root_.add_apply]
    exact (Lp.coeFn_add _ _).trans ((ha v).add (hb v))
  obtain ⟨r,hr,hkr,hdr⟩ := hr x
  obtain ⟨s,hs,hls,hes⟩ := hs x
  exact ⟨r + s, hr.add hs, (Lp.coeFn_add _ _).trans (hkr.add hls), by simp only [hdr, hes, Pi.add_apply, map_add]⟩

theorem HasContinuousDiagonal.smul (h : HasContinuousDiagonal A d) (z : ℂ) :
    HasContinuousDiagonal (z • A) (fun x => z * d x) := by
  obtain ⟨k,hk,ha,hr⟩ := h
  refine ⟨fun x => conj z • k x, hk.const_smul (conj z), fun v => ?_, fun x => ?_⟩
  · simp only [inner_smul_left, starRingEnd_apply, star_star, _root_.smul_apply]
    exact (Lp.coeFn_smul _ _).trans ((ha v).const_smul z)
  obtain ⟨r,hr,hkr,hdr⟩ := hr x
  refine ⟨conj z • r, hr.const_smul (conj z), (Lp.coeFn_smul _ _).trans (hkr.const_smul _), ?_⟩
  simp only [hdr, Pi.smul_apply, smul_eq_mul, map_mul, starRingEnd_apply, star_star]

theorem HasContinuousDiagonal.mul_adjoint {k m : X → E} (hk : Continuous k) (hm : Continuous m)
    (ha : ∀ v : E, ⇑(A v) =ᵐ[ν] fun x => inner ℂ (k x) v)
    (hb : ∀ v : E, ⇑(B v) =ᵐ[ν] fun x => inner ℂ (m x) v) :
    HasContinuousDiagonal (A * B.adjoint) (fun x => inner ℂ (k x) (m x)) := by
  refine ⟨fun x => B (k x), B.continuous.comp hk, fun v => ?_, fun x => ?_⟩
  · simp only [← ContinuousLinearMap.adjoint_inner_right]
    exact ha (B.adjoint v)
  exact ⟨_, hm.inner continuous_const, hb (k x), (inner_conj_symm _ _).symm⟩

end Diagonal
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)

local notation "μ" => canonicalMeasure F G
local notation "Γ" => canonicalRationalSubgroup F G
local notation "Y" => CanonicalQuotient F G
local notation "H" => Lp ℂ 2 μ
local notation "A" => AdelicGroupPoints F G
local notation "dg" => (Measure.haar : Measure A)
local notation "δ" => canonicalSubgroupHaarMeasure F G centralSplitTorusCharacter hG
local notation "R" => canonicalL2IntegratedAction hG

/-- The period of a test along the conjugate of the canonical rational subgroup. -/
def canonicalPeriod (f : C_c(A, ℂ)) (x : Y) : ℂ :=
  ∫ r, f (x.out⁻¹ * ((r : Γ).val * x.out)) ∂(δ)

theorem canonicalRow_rep (f : C_c(A, ℂ)) (hf : Integrable f dg) (v : H) :
    ⇑(R f hf v) =ᵐ[μ] fun x => inner ℂ (canonicalRow hG f x) v :=
  (canonicalL2IntegratedAction_ae_eq hG f hf v).trans
    (Filter.Eventually.of_forall fun x => (canonicalRow_out hG f x v).symm)

/-- The geometric diagonal of one integrated operator by quotient unfolding. -/
theorem canonicalPeriod_diagonal (f : C_c(A, ℂ)) (hf : Integrable f dg) :
    HasContinuousDiagonal (R f hf) (canonicalPeriod hG f) := by
  let := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  let : IsFiniteMeasure μ := connectedReductiveQuotientFiniteVolume F G hG _ _
    (isSplitComponent_canonicalRestrictionComponent F G)
  have hΓ := isClosed_canonicalRationalSubgroup F G centralSplitTorusCharacter hG
  let := canonicalSubgroupHaarMeasure_isHaarMeasure F G centralSplitTorusCharacter hG
  let := canonicalSubgroupHaarMeasure_sigmaFinite hG
  refine ⟨canonicalRow hG f, continuous_canonicalRow hG f, canonicalRow_rep hG f hf, fun x => ?_⟩
  let w : C_c(A, ℂ) :=
    { toFun := fun b => star (f (x.out⁻¹ * b))
      continuous_toFun := (f.continuous.comp (continuous_const.mul continuous_id)).star
      hasCompactSupport' := (f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft x.out⁻¹)).comp_left
        (star_zero _) }
  obtain ⟨hw,_,v,_,hv,hv'⟩ := quotientL2Unfolding Γ hΓ δ dg μ
    (canonicalMeasure_isCompatible F G centralSplitTorusCharacter hG) w
  have he : canonicalRow hG f x = v := by
    apply ext_inner_right ℂ
    intro z
    rw [canonicalRow_out, (hv' z).2.2, canonicalL2Smoothing, rightConvolution,
      ← integral_mul_left_eq_self (fun a => star (w a) * z (leftQuotientMap Γ a)) x.out]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun a => ?_
    change _ = star (star (f (x.out⁻¹ * (x.out * a)))) * _
    rw [star_star, inv_mul_cancel_left]
    rfl
  refine ⟨_, hw, he.symm ▸ hv, ?_⟩
  have he' : quotientAverage Γ δ w x = ∫ r, w ((r : Γ).val * x.out) ∂(δ) := by
    conv_lhs => rw [← Quotient.out_eq x]
    rfl
  rw [he', ← integral_conj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => (star_star _).symm

theorem canonicalProduct_diagonal (f g : C_c(A, ℂ)) (hf : Integrable f dg) (hg : Integrable g dg) :
    HasContinuousDiagonal (R f hf * (R g hg).adjoint)
      (fun x => inner ℂ (canonicalRow hG f x) (canonicalRow hG g x)) :=
  HasContinuousDiagonal.mul_adjoint (continuous_canonicalRow hG f) (continuous_canonicalRow hG g)
    (canonicalRow_rep hG f hf) (canonicalRow_rep hG g hg)

end Langlands.KazhdanPatterson.RankTwoMoments
