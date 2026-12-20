import Langlands.Endoscopy.Generic.TwistedOrbitalDescent
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.BaseChange.RegularTransferMeasures

/-! # Quotient integration for twisted descent -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis TraceFormula QuotientIntegration Tempered BaseChange
open scoped Pointwise

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe g h

namespace TwistedOrbitalDescent

private theorem lift {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (m : H) (b : SchwartzBruhat H) (ν : Measure H)
    (νC : Measure (twistedCentralizer (MonoidHom.id H) m)) [νC.IsHaarMeasure]
    [νC.IsMulRightInvariant] (q : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) m)))
    (hq : IsCompatible (twistedCentralizer (MonoidHom.id H) m) ν νC q)
    (hb : HasCompactSupport (twistedOrbitFunction (MonoidHom.id H) m b)) :
    ∃ l : H → ℂ, Continuous l ∧ HasCompactSupport l ∧
      (∀ j : H, (∫ z, l (z.val * j) ∂νC) = b (j⁻¹ * m * j)) ∧
      (∫ j, l j ∂ν) = orbitalIntegral m q b := by
  let C := twistedCentralizer (MonoidHom.id H) m
  obtain ⟨r, _, hr⟩ := exists_compactNormalization_of_isMulRightInvariant C
    (isClosed_twistedCentralizer (MonoidHom.id H) continuous_id m) νC _ hb
  let l (j : H) := (r j : ℂ) * b (j⁻¹ * m * j)
  have hc : Continuous l := (Complex.continuous_ofReal.comp r.continuous).mul
    (b.continuous.comp ((continuous_inv.mul continuous_const).mul continuous_id))
  have hs : HasCompactSupport l := (r.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have ha (j : H) : (∫ z, l (z.val * j) ∂νC) = b (j⁻¹ * m * j) := by
    have he (z : C) : l (z.val * j) = (r (z.val * j) : ℂ) * b (j⁻¹ * m * j) := by
      have he' : (z.val * j)⁻¹ * m * (z.val * j) = j⁻¹ * m * j :=
        twistedConj_left_mul (MonoidHom.id H) m z j
      unfold l
      rw [he']
    simp_rw [he, integral_mul_const, integral_complex_ofReal]
    by_cases h : b (j⁻¹ * m * j) = 0
    · rw [h, mul_zero]
    rw [hr j (subset_tsupport (twistedOrbitFunction (MonoidHom.id H) m b) h),
      Complex.ofReal_one, one_mul]
  refine ⟨l, hc, hs, ha, ?_⟩
  rw [← hq.integral_formula l hc hs]
  apply integral_congr_ae
  filter_upwards with x
  induction x using Quotient.inductionOn with
  | h j => exact ha j

private theorem kernel {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] {H : Type h} [TopologicalSpace H] [T2Space H] (ι : H → G) (hi : Continuous ι)
    (u : SchwartzBruhat G) (l : H → ℂ) (hc : Continuous l) (hs : HasCompactSupport l) :
    let K := fun (p : G × H) => u (p.1⁻¹ * ι p.2) * l p.2
    Continuous K ∧ HasCompactSupport K := by
  intro K
  refine ⟨(u.continuous.comp (continuous_fst.inv.mul (hi.comp continuous_snd))).mul
    (hc.comp continuous_snd), ?_⟩
  apply HasCompactSupport.of_support_subset_isCompact
    (((hs.image hi).mul u.hasCompactSupport.inv).prod hs)
  intro p hp
  have hp' : u (p.1⁻¹ * ι p.2) ≠ 0 ∧ l p.2 ≠ 0 := mul_ne_zero_iff.mp hp
  have hl := subset_tsupport l hp'.2
  have hu := subset_tsupport _ hp'.1
  refine ⟨⟨ι p.2, ⟨p.2, hl, rfl⟩, (p.1⁻¹ * ι p.2)⁻¹, ?_, ?_⟩, hl⟩
  · simpa using hu
  · group

end TwistedOrbitalDescent

set_option maxHeartbeats 800000 in
theorem twistedOrbitalDescent : TwistedOrbitalDescentStatement.{g,h} := by
  intro G _ _ _ _ _ _ _ H _ _ _ _ _ _ _ μ _ _ _ ν _ θ ι V δ P u b hθ hi hf
  constructor
  · intro m hm Z C μZ νC qG qH e hG hH he hpres hb
    obtain ⟨hμZ, hrZ, hqG⟩ := hG
    obtain ⟨hνC, hrC, hqH⟩ := hH
    obtain ⟨l, hl, hs, hav, ho⟩ := TwistedOrbitalDescent.lift m b ν νC qH hqH hb
    let K (x : G) (j : H) := u (x⁻¹ * ι j) * l j
    let a (x : G) := ∫ j, K x j ∂ν
    have hK : Continuous (Function.uncurry K) ∧ HasCompactSupport (Function.uncurry K) :=
      TwistedOrbitalDescent.kernel ι hi u l hl hs
    have hc : Continuous a := by
      apply continuousOn_univ.mp
      apply continuousOn_integral_of_compact_support hs hK.1.continuousOn
      intro x j _ hj
      simp only [K, image_eq_zero_of_notMem_tsupport hj, mul_zero]
    have hsa : HasCompactSupport a := by
      apply HasCompactSupport.of_support_subset_isCompact (hK.2.image continuous_fst)
      intro x hx
      by_contra hy
      apply hx
      apply integral_eq_zero_of_ae
      filter_upwards with j
      by_contra hn
      exact hy ⟨(x,j), subset_tsupport _ hn, rfl⟩
    have hZ : IsClosed (Z : Set G) := isClosed_twistedCentralizer θ.toMonoidHom hθ (ι m)
    have hqa (x : G) : quotientAverage Z μZ a (Quotient.mk _ x) =
        ∫ j, u (x⁻¹ * ι j) * b (j⁻¹ * m * j) ∂ν := by
      rw [quotientAverage_mk, ← hpres.integral_comp
        e.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
      let L (z : C) (j : H) := u (x⁻¹ * ι j) * l (z.val * j)
      have heq (z : C) : a ((e z).val * x) = ∫ j, L z j ∂ν := by
        unfold a
        rw [← integral_mul_left_eq_self (K ((e z).val * x)) z.val]
        apply integral_congr_ae
        filter_upwards with j
        simp only [K, L, he, mul_inv_rev, map_mul, mul_assoc, inv_mul_cancel_left]
      have hL (p : C × H) : L p.1 p.2 = K ((e p.1).val * x) (p.1.val * p.2) := by
        simp only [K, L, he, mul_inv_rev, map_mul, mul_assoc, inv_mul_cancel_left]
      have hcL : Continuous (Function.uncurry L) :=
        (u.continuous.comp (continuous_const.mul (hi.comp continuous_snd))).mul
          (hl.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_snd))
      have hLZ : Topology.IsClosedEmbedding (fun z : C => (e z).val * x) :=
        (Homeomorph.mulRight x).isClosedEmbedding.comp
          (hZ.isClosedEmbedding_subtypeVal.comp e.toHomeomorph.isClosedEmbedding)
      have hLco : HasCompactSupport (Function.uncurry L) := by
        let D := (fun z : C => (e z).val * x) ⁻¹' (Prod.fst '' tsupport (Function.uncurry K))
        have hd : IsCompact D := hLZ.isCompact_preimage (hK.2.image continuous_fst)
        apply HasCompactSupport.of_support_subset_isCompact (hd.prod
          ((hd.image (continuous_subtype_val (p := fun z => z ∈ C))).inv.mul hs))
        intro p hp
        have hp' : K ((e p.1).val * x) (p.1.val * p.2) ≠ 0 := (hL p) ▸ hp
        have hmem : p.1 ∈ D := ⟨((e p.1).val * x, p.1.val * p.2),
          subset_tsupport (Function.uncurry K) hp', rfl⟩
        have hlp : l (p.1.val * p.2) ≠ 0 := (mul_ne_zero_iff.mp hp').2
        exact ⟨hmem, p.1.val⁻¹, by simpa using (show p.1.val ∈ (Subtype.val : C → H) '' D from
          ⟨p.1, hmem, rfl⟩), p.1.val * p.2, subset_tsupport l hlp, inv_mul_cancel_left _ _⟩
      simp_rw [heq]
      rw [integral_integral_swap_of_hasCompactSupport hcL hLco]
      apply integral_congr_ae
      filter_upwards with j
      unfold L
      rw [integral_const_mul]
      exact congrArg (u (x⁻¹ * ι j) * ·) (hav j)
    have heq : twistedOrbitFunction θ.toMonoidHom (ι m) (P u b) =
        fun q => (δ : ℂ)⁻¹ * quotientAverage Z μZ a q := by
      funext q
      induction q using Quotient.inductionOn with
      | h x =>
        rw [twistedOrbitFunction_mk, hqa]
        simpa only [map_inv, inv_inv, MulEquiv.coe_toMonoidHom] using (hf u b).2 x⁻¹ m hm
    rw [twistedOrbitalIntegral, heq, integral_const_mul, hqG.integral_formula a hc hsa]
    unfold a
    rw [integral_integral_swap_of_hasCompactSupport hK.1 hK.2, ← ho, Distribution.ofMeasure_apply]
    have hui (j : H) : (∫ x, u (x⁻¹ * ι j) ∂μ) = ∫ x, u x ∂μ := by
      rw [integral_inv_eq_self (fun x => u (x * ι j)) μ, integral_mul_right_eq_self]
    simp only [K, integral_mul_const, hui, integral_const_mul]
  · intro y q hy
    apply integral_eq_zero_of_ae
    filter_upwards with p
    induction p using Quotient.inductionOn with
    | h x =>
      rw [twistedOrbitFunction_mk]
      by_contra hn
      obtain ⟨g, _, m, _, hm, hg⟩ := (hf u b).1 _ hn
      apply hy m hm
      refine ⟨(x * g)⁻¹, Subgroup.mem_top _, ?_⟩
      change g * ι m * (θ g)⁻¹ = x⁻¹ * y * θ x at hg
      change ((x * g)⁻¹)⁻¹ * ι m * θ ((x * g)⁻¹) = y
      rw [inv_inv, map_inv, map_mul, mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc (ι m),
        ← mul_assoc g, ← mul_assoc g, hg]
      group

end Langlands.Endoscopy.Generic
