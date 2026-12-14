import Langlands.Covering.KazhdanPatterson.KPFixedCentreRealization

/-! # Central characters in the action of cutoff tests -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory Set
open scoped Pointwise

section Cutoff
variable {Z : Type*} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [T2Space Z]
  [MeasurableSpace Z] [BorelSpace Z] {Λ : Subgroup Z} [DiscreteTopology Λ]
  {w v : Z → ℂ} (μ : Measure Z) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]

/-- The integral of an invariant function against a cutoff is independent of the cutoff. -/
theorem kpTraceCutoff.independent (hw : kpTraceCutoff Λ w) (hv : kpTraceCutoff Λ v)
    {H : Z → ℂ} (hc : Continuous H) (hi : ∀ a : Λ, ∀ z, H (a.val * z) = H z) :
    (∫ z, w z * H z ∂μ) = ∫ z, v z * H z ∂μ := by
  rw [← (hv.sum_integral Λ μ (F := fun z => w z * H z) (hw.1.mul hc) (hw.2.1.mul_right (f' := H))).2,
    ← (hw.sum_integral Λ μ (F := fun z => v z * H z) (hv.1.mul hc) (hv.2.1.mul_right (f' := H))).2,
    ← (Equiv.inv Λ).tsum_eq (fun a : Λ => kpTraceCutoffIntegral μ v (fun z => w z * H z) a.val)]
  apply tsum_congr
  intro a
  unfold kpTraceCutoffIntegral
  simp only [Equiv.inv_apply]
  rw [← integral_mul_left_eq_self (fun z => v z * (w ((a⁻¹).val * z) * H ((a⁻¹).val * z))) a.val]
  simp only [Subgroup.coe_inv, inv_mul_cancel_left, hi a, mul_left_comm]

/-- A nontrivial character trivial on the lattice has zero cutoff integral. -/
theorem kpTraceCutoff.orthogonal (hw : kpTraceCutoff Λ w) {H : Z → ℂ} (hc : Continuous H)
    (hi : ∀ a : Λ, ∀ z, H (a.val * z) = H z) (x : Z) (hx : ∀ z, x * z = z * x)
    (hm : ∀ z, H (x * z) = H x * H z) (hne : H x ≠ 1) :
    (∫ z, w z * H z ∂μ) = 0 := by
  have hv : kpTraceCutoff Λ (fun z => w (x * z)) := by
    refine ⟨hw.1.comp (continuous_const.mul continuous_id), hw.2.1.comp_homeomorph (Homeomorph.mulLeft x), ?_⟩
    intro z
    simp_rw [← mul_assoc, hx, mul_assoc]
    exact hw.2.2 _
  have he : (∫ z, w z * H z ∂μ) = H x * ∫ z, w z * H z ∂μ := by
    conv_lhs => rw [← integral_mul_left_eq_self (fun z => w z * H z) x]
    conv_rhs => rw [hw.independent μ hv hc hi, ← integral_const_mul]
    simp_rw [hm, mul_left_comm (w _) (H x)]
  by_contra hn
  exact hne (mul_right_cancel₀ hn (he.symm.trans (one_mul _).symm))

open Langlands.Global LeftCosetSpace

variable [SecondCountableTopology Z]

omit [T2Space Z] [DiscreteTopology Λ] in
/-- The diagonal scalar uses exactly the quotient volume for counting measure on the lattice. -/
theorem kpTraceCutoff.volume (hw : kpTraceCutoff Λ w) (hd : IsDiscrete (Λ : Set Z)) :
    (∫ z, w z ∂μ) = ((discreteQuotientMeasure Λ hd μ).real univ : ℂ) := by
  let := countable_of_isDiscrete Λ hd
  have ha : automorphize Λ w = fun _ => (1 : ℂ) := by
    funext q
    obtain ⟨z, rfl⟩ := mk_surjective Λ q
    exact hw.2.2 z
  have hm : AEStronglyMeasurable (automorphize Λ w) (discreteQuotientMeasure Λ hd μ) := by
    rw [ha]
    exact aestronglyMeasurable_const
  rw [integral_eq_integral_automorphize Λ μ (isFundamentalDomain Λ hd μ)
    (hw.1.integrable_of_hasCompactSupport hw.2.1) hm, ha, integral_const]
  simp [discreteQuotientMeasure]

omit [T2Space Z] [DiscreteTopology Λ] [IsFiniteMeasureOnCompacts μ] in
/-- A nonzero locally finite invariant measure gives strictly positive real quotient volume. -/
theorem kpTraceCutoff.volume_pos [IsLocallyFiniteMeasure μ] (hw : kpTraceCutoff Λ w)
    (hd : IsDiscrete (Λ : Set Z)) (hμ : μ ≠ 0) :
    0 < (discreteQuotientMeasure Λ hd μ).real univ := by
  have hK : IsCompact (univ : Set (Global.LeftCosetSpace Λ)) := by
    have he : mk Λ '' tsupport w = univ := by
      apply eq_univ_of_forall
      intro q
      obtain ⟨z, rfl⟩ := mk_surjective Λ q
      obtain ⟨a, ha⟩ : ∃ a : Λ, w (a.val * z) ≠ 0 := by
        by_contra! h
        have := hw.2.2 z
        simp [h] at this
      exact ⟨_, subset_closure ha, mk_subgroup_mul Λ a z⟩
    rw [← he]
    exact hw.2.1.isCompact.image (continuous_mk Λ)
  let := isLocallyFiniteMeasure_discreteQuotientMeasure Λ hd μ
  exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr
    (discreteQuotientMeasure_ne_zero Λ hd μ hμ)) hK.measure_lt_top.ne

end Cutoff

namespace KPTraceCentralTest
variable {G : Type*} [Group G] [TopologicalSpace G]
  [MeasurableSpace G]
  {Γ : Subgroup G} (t : KPTraceCentralTest Γ)
local notation "Z" => Subgroup.center G

/-- The scalar by which central cutoff averaging changes the action in character `χ`. -/
def cutScalar (χ : Z →* ℂˣ) : ℂ :=
  ∫ z, t.w z * (t.ω z : ℂ) * (χ z : ℂ)⁻¹ ∂t.μ

theorem cutScalar_self : t.cutScalar t.ω = ∫ z, t.w z ∂t.μ := by
  simp [cutScalar]

variable [IsTopologicalGroup G] [T2Space G] [BorelSpace G]

theorem cutScalar_eq_zero [DiscreteTopology (Γ.subgroupOf Z)] {χ : Z →* ℂˣ}
    (hc : Continuous χ) (ht : ∀ z : Z, z.val ∈ Γ → χ z = 1) (hne : χ ≠ t.ω) :
    t.cutScalar χ = 0 := by
  let := t.invariant
  let := t.finite
  obtain ⟨x, hx⟩ : ∃ x, χ x ≠ t.ω x := Function.ne_iff.mp (fun h => hne (DFunLike.coe_injective h))
  let H := fun z => (t.ω z : ℂ) * (χ z : ℂ)⁻¹
  have hH : Continuous H := (Units.continuous_val.comp t.continuous_char).mul
    ((Units.continuous_val.comp hc).inv₀ (fun z => (χ z).ne_zero))
  unfold cutScalar
  simp_rw [mul_assoc]
  refine t.cutoff.orthogonal t.μ hH ?_ x (fun z => Subtype.ext (Subgroup.mem_center_iff.mp z.property x.val)) ?_ ?_
  · intro a z
    simp [t.trivial a.val a.property, ht a.val a.property]
  · intro z
    simp only [map_mul, Units.val_mul, mul_inv_rev]
    ring
  · intro h
    exact hx (Units.ext ((mul_inv_eq_one₀ (χ x).ne_zero).mp h).symm)

variable [LocallyCompactSpace G] [SecondCountableTopology G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (dg : Measure G) [dg.IsHaarMeasure]

/-- The action of the cutoff average on a continuous central eigenfunction. -/
theorem integral_cut_smul {χ : Z →* ℂˣ} {F : G → E} (hc : Continuous F)
    (he : ∀ z : Z, ∀ g, F (z.val * g) = (χ z : ℂ) • F g) :
    (∫ g, t.cut g • F g ∂dg) = t.cutScalar χ • ∫ g, t.f g • F g ∂dg := by
  let := t.finite
  let I := fun (g : G) (z : Z) => (t.w z * (t.f (z.val * g) * (t.ω z : ℂ))) • F g
  have hI : Continuous (Function.uncurry I) :=
    ((t.cutoff.1.comp continuous_snd).mul
      ((t.continuous.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)).mul
      (Units.continuous_val.comp (t.continuous_char.comp continuous_snd)))).smul (hc.comp continuous_fst)
  have hs : HasCompactSupport (Function.uncurry I) := by
    have hw := t.cutoff.2.1.isCompact
    apply HasCompactSupport.of_support_subset_isCompact
      (((hw.image continuous_subtype_val).inv.mul t.compact.isCompact).prod hw)
    rintro ⟨g,z⟩ h
    have hz : t.w z ≠ 0 := fun h0 => h (by simp [I, h0])
    have hg : t.f (z.val * g) ≠ 0 := fun h0 => h (by simp [I, h0])
    exact ⟨⟨z.val⁻¹, inv_mem_inv.mpr ⟨z, subset_closure hz, rfl⟩, z.val * g,
      subset_closure hg, inv_mul_cancel_left _ _⟩, subset_closure hz⟩
  have hZ : IsClosed (Z : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace Z := hZ.locallyCompactSpace
  have : SecondCountableTopology Z := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SigmaFinite t.μ := by infer_instance
  have hf := integral_integral_swap (μ := dg) (ν := t.μ) (f := I)
    (hI.integrable_of_hasCompactSupport hs)
  refine Eq.trans ?_ (hf.trans ?_)
  · apply integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    unfold I cut kpTraceCutoffAverage
    rw [integral_smul_const]
    rfl
  · unfold cutScalar
    rw [← integral_smul_const]
    apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    rw [← integral_smul, ← integral_mul_left_eq_self
      (fun g => (t.w z * (t.ω z : ℂ) * (χ z : ℂ)⁻¹) • (t.f g • F g)) z.val]
    apply integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    unfold I
    rw [he, smul_smul, smul_smul]
    congr 1
    field_simp

end KPTraceCentralTest
end Langlands.KazhdanPatterson
