import Langlands.Covering.KazhdanPatterson.KPTraceGeometricComparison
import Langlands.TraceFormula.QuotientRightRegular

/-! # Central action on the image of a cutoff test -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Set
open scoped Pointwise

section Periodic
variable {Z : Type*} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [T2Space Z]
  [MeasurableSpace Z] [BorelSpace Z] (Λ : Subgroup Z) [DiscreteTopology Λ]
  (μ : Measure Z) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
  {w v F : Z → ℂ}

private theorem cutoffProduct (hw : kpTraceCutoff Λ w) (hv : kpTraceCutoff Λ v)
    (hc : Continuous F) (hp : ∀ a : Λ, ∀ z, F (a.val * z) = F z) :
    ∫ z, v z * F z ∂μ = ∑' a : Λ, kpTraceCutoffIntegral μ (fun z => w z * F z) v a.val := by
  have h := (kpTraceCutoff.sum_integral Λ hw μ (hv.1.mul hc) (hv.2.1.mul_right)).2
  refine h.symm.trans (tsum_congr fun a => ?_)
  unfold kpTraceCutoffIntegral
  apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  rw [Pi.mul_apply, hp a]
  ring

/-- The integral of a periodic function against a cutoff is independent of
which compactly supported cutoff is used. -/
theorem kpTraceCutoff.integral_periodic (hw : kpTraceCutoff Λ w) (hv : kpTraceCutoff Λ v)
    (hc : Continuous F) (hp : ∀ a : Λ, ∀ z, F (a.val * z) = F z) :
    ∫ z, v z * F z ∂μ = ∫ z, w z * F z ∂μ := by
  rw [cutoffProduct Λ μ hw hv hc hp, cutoffProduct Λ μ hv hw hc hp]
  refine Eq.trans ?_ ((Equiv.inv Λ).tsum_eq
    (fun a : Λ => kpTraceCutoffIntegral μ (fun z => v z * F z) w a.val))
  apply tsum_congr
  intro a
  change (∫ z, w z * F z * v (a.val * z) ∂μ) = ∫ z, v z * F z * w (a.val⁻¹ * z) ∂μ
  rw [← integral_mul_left_eq_self (fun z => v z * F z * w (a.val⁻¹ * z)) a.val]
  apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  rw [hp a, inv_mul_cancel_left]
  ring

omit [MeasurableSpace Z] [BorelSpace Z] [DiscreteTopology Λ] [T2Space Z] in
theorem kpTraceCutoff.translate (hw : kpTraceCutoff Λ w) (t : Z) :
    kpTraceCutoff Λ (fun z => w (t * z)) := by
  refine ⟨hw.1.comp (continuous_const.mul continuous_id), hw.2.1.comp_homeomorph
    (Homeomorph.mulLeft t), fun z => ?_⟩
  simpa only [mul_left_comm t] using hw.2.2 (t * z)

end Periodic

namespace KPTraceCentralTest
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Γ : Subgroup G} (s : KPTraceCentralTest Γ) (μ : Measure G) [μ.IsHaarMeasure]
local notation "Z" => Subgroup.center G
local notation "Λ" => Γ.subgroupOf (Subgroup.center G)

/-- Pair the original test with a translated coefficient, including the
central character factor. -/
def coefficient (L : G → ℂ) (z : Z) : ℂ :=
  (s.ω z : ℂ) * ∫ g, s.f g * L (z.val⁻¹ * g) ∂μ

theorem cut_pairing {L : G → ℂ} (hL : Continuous L) :
    ∫ g, s.cut g * L g ∂μ = ∫ z, s.w z * s.coefficient μ L z ∂s.μ := by
  let := s.finite
  have hZ : IsClosed (Z : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace Z := hZ.locallyCompactSpace
  have : SecondCountableTopology Z := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SigmaCompactSpace Z := inferInstance
  let I (g : G) (z : Z) := s.w z * (s.f (z.val * g) * (s.ω z : ℂ)) * L g
  have hc : Continuous (Function.uncurry I) :=
    ((s.cutoff.1.comp continuous_snd).mul
      ((s.continuous.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)).mul
      (Units.continuous_val.comp (s.continuous_char.comp continuous_snd)))).mul (hL.comp continuous_fst)
  have hk : HasCompactSupport (Function.uncurry I) := by
    have hw := s.cutoff.2.1.isCompact
    apply HasCompactSupport.of_support_subset_isCompact
      (((hw.image continuous_subtype_val).inv.mul s.compact.isCompact).prod hw)
    rintro ⟨g,z⟩ hn
    obtain ⟨hw', hf⟩ := mul_ne_zero_iff.mp (left_ne_zero_of_mul (show I g z ≠ 0 from hn))
    exact ⟨⟨z.val⁻¹, inv_mem_inv.mpr ⟨z, subset_closure hw', rfl⟩,
      z.val * g, subset_closure (left_ne_zero_of_mul hf), inv_mul_cancel_left _ _⟩, subset_closure hw'⟩
  have he := integral_integral_swap (μ := μ) (ν := s.μ) (f := I)
    (hc.integrable_of_hasCompactSupport hk)
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    unfold I
    rw [integral_mul_const]
    rfl
  · apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    unfold coefficient
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_mul_left_eq_self (fun g => s.w z * ((s.ω z : ℂ) * (s.f g * L (z.val⁻¹ * g)))) z.val]
    apply integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    unfold I
    rw [inv_mul_cancel_left]
    ring

variable [DiscreteTopology (Γ.subgroupOf (Subgroup.center G))]

theorem cut_pairing_translate {L : G → ℂ} (hL : Continuous L)
    (hp : ∀ a : Z, a.val ∈ Γ → ∀ g, L (a.val * g) = L g) (t : Z) :
    ∫ g, s.cut g * L (t.val * g) ∂μ = (s.ω t : ℂ) * ∫ g, s.cut g * L g ∂μ := by
  let := s.invariant
  let _ : CommGroup Z := { (inferInstance : Group Z) with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property a.val) }
  let := s.finite
  have hc : Continuous (s.coefficient μ L) := by
    apply (Units.continuous_val.comp s.continuous_char).mul
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support s.compact.isCompact
    · exact ((s.continuous.comp continuous_snd).mul
        (hL.comp ((continuous_subtype_val.comp continuous_fst).inv.mul continuous_snd))).continuousOn
    · intro z g _ hg
      rw [image_eq_zero_of_notMem_tsupport hg, zero_mul]
  have hper (a : Λ) (z : Z) : s.coefficient μ L (a.val * z) = s.coefficient μ L z := by
    unfold coefficient
    rw [map_mul, s.trivial a.val a.property, one_mul, mul_comm a.val, Subgroup.coe_mul,
      mul_inv_rev]
    simp_rw [mul_assoc, show ∀ g, L (a.val.val⁻¹ * g) = L g from hp a.val⁻¹ (Γ.inv_mem a.property)]
  rw [s.cut_pairing μ (show Continuous (fun g => L (t.val * g)) from
      hL.comp (continuous_const.mul continuous_id)), s.cut_pairing μ hL,
    ← kpTraceCutoff.integral_periodic Λ s.μ s.cutoff (kpTraceCutoff.translate Λ s.cutoff t) hc hper,
    ← integral_const_mul, ← integral_mul_left_eq_self
      (fun z => s.w z * s.coefficient μ (fun g => L (t.val * g)) z) t]
  apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  unfold coefficient
  rw [map_mul, Units.val_mul, mul_comm t z, Subgroup.coe_mul, mul_inv_rev]
  simp only [mul_assoc, mul_inv_cancel_left]
  ring

open Langlands.TraceFormula Langlands.QuotientIntegration Langlands.Global

section Quotient
variable [MeasurableSpace (LeftQuotient Γ)] (ν : Measure (LeftQuotient Γ))
  (hν : ∀ g : G, MeasurePreserving (rightTranslate Γ g) ν ν)

local notation "RR" => quotientRightRegular Γ ν hν
local notation "E" => Lp ℂ 2 ν

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [DiscreteTopology (Γ.subgroupOf (Subgroup.center G))] in
private theorem periodic_right (a : Z) (ha : a.val ∈ Γ) (y : E) : RR a.val y = y := by
  refine Lp.ext ((quotientRightRegular_coeFn Γ ν hν _ y).trans
    (Filter.Eventually.of_forall fun q => congrArg (⇑y) ?_))
  induction q using Quotient.inductionOn with
  | h x =>
    rw [rightTranslate_mk, Subgroup.mem_center_iff.mp a.property x]
    exact LeftCosetSpace.mk_subgroup_mul Γ ⟨a.val, ha⟩ x

omit [DiscreteTopology (Γ.subgroupOf (Subgroup.center G))] in
/-- Convolution with the cutoff average on the left quotient takes values
in the eigenspace for the prescribed character of the entire centre. -/
theorem central_range [DiscreteTopology Γ] (x : E) (hx : Continuous fun g => RR g x) (t : Z) :
    RR t.val (∫ g, s.cut g • RR g x ∂μ) = (s.ω t : ℂ) • ∫ g, s.cut g • RR g x ∂μ := by
  let := discreteTopology_subgroupOf Γ (Subgroup.center G)
  let := s.finite
  obtain ⟨hc, hf⟩ := kpTraceCutoffAverage_compact Λ (Z).subtype s.ω s.μ
    continuous_subtype_val s.continuous_char s.cutoff s.continuous s.compact
  have hi : Integrable (fun g => s.cut g • RR g x) μ :=
    (hc.smul hx).integrable_of_hasCompactSupport hf.smul_right
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro ℓ
  have hp (a : Z) (ha : a.val ∈ Γ) (g : G) : ℓ (RR (a.val * g) x) = ℓ (RR g x) := by
    rw [map_mul, mul_apply_eq_comp, periodic_right ν hν a ha]
  have he := s.cut_pairing_translate μ (L := fun g => ℓ (RR g x)) (ℓ.continuous.comp hx) hp t
  rw [map_smul, ← ℓ.integral_comp_comm hi]
  change (ℓ.comp (RR t.val)) (∫ g, s.cut g • RR g x ∂μ) = _
  rw [← (ℓ.comp (RR t.val)).integral_comp_comm hi]
  simpa only [map_smul, ContinuousLinearMap.comp_apply, smul_eq_mul, map_mul,
    mul_apply_eq_comp] using he

end Quotient
end KPTraceCentralTest
end Langlands.KazhdanPatterson
