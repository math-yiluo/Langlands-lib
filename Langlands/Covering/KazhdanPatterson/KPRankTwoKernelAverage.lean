import Langlands.GroupTheory.CentralCocycle
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Complex.Basic

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.RankTwoMatching

open MeasureTheory Set
open NormalizedTwoCocycle.Extension
open scoped Classical
attribute [local instance] trivialCoefficientAction

-- The null-set saturation argument for the covering Weyl formula also applies to an
-- average of a test times a character, without regularity of either factor.
private theorem integrable_downstairs
    {E B : Type*} [Group E] [Group B] [MeasurableSpace E] [MeasurableSpace B]
    [MeasurableMul E] [StandardBorelSpace E] [MeasurableSpace.CountablySeparated B]
    (p : E →* B) [Countable p.ker] (hp : Measurable p) (hs : Function.Surjective p)
    (μ : Measure E) [μ.IsMulLeftInvariant] {f : B → ℂ}
    (hf : Integrable (f ∘ p) μ) : Integrable f (μ.map p) := by
  let g := hf.aestronglyMeasurable.mk (f ∘ p)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null
    (ae_iff.mp hf.aestronglyMeasurable.ae_eq_mk)
  let A := p '' N
  have hpre : p ⁻¹' A = ⋃ k : p.ker, (fun x => k.val * x) ⁻¹' N := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      let k : p.ker := ⟨y * x⁻¹, by simp only [MonoidHom.mem_ker, map_mul, map_inv, hyx,
        mul_inv_cancel]⟩
      exact mem_iUnion.mpr ⟨k, by simpa only [mem_preimage, k, inv_mul_cancel_right] using hy⟩
    · intro hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      exact ⟨k.val * x, hk, by rw [map_mul, MonoidHom.mem_ker.mp k.property, one_mul]⟩
  have hAm : MeasurableSet A := (hp.measurableSet_preimage_iff_of_surjective hs).mp (by
    rw [hpre]
    exact MeasurableSet.iUnion fun k => hNm.preimage (measurable_const_mul k.val))
  have hA0 : μ.map p A = 0 := by
    rw [Measure.map_apply hp hAm, hpre, measure_iUnion_null_iff]
    exact fun k => ((measurePreserving_mul_left μ k.val).measure_preimage hNm.nullMeasurableSet).trans hN0
  let f' := Aᶜ.indicator f
  have heq : f' ∘ p = (p ⁻¹' A)ᶜ.indicator g := by
    funext x
    by_cases hx : p x ∈ A
    · simp [f', indicator_of_notMem, hx]
    · have hfg : f (p x) = g x := by
        by_contra hne
        exact hx ⟨x, hN hne, rfl⟩
      simpa [f', indicator_of_mem, hx] using hfg
  have hf' : Measurable f' := (hp.measurable_comp_iff_of_surjective hs).mp
    (heq ▸ hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator (hAm.preimage hp).compl)
  have hfmeas : AEStronglyMeasurable f (μ.map p) := hf'.aestronglyMeasurable.congr
    ((measure_eq_zero_iff_ae_notMem.mp hA0).mono fun y hy => indicator_of_mem hy (f := f))
  exact (integrable_map_measure hfmeas hp.aemeasurable).mpr hf

variable {B A : Type} [Group B] [CommGroup A] [Fintype A]
    (G : CentralTwoCocycle B A)

theorem kernel_average [MeasurableSpace B] [MeasurableSpace.CountablySeparated B]
    [MeasurableSpace G.Extension] [StandardBorelSpace G.Extension] [MeasurableMul G.Extension]
    (hp : Measurable (projection G)) (μ : Measure G.Extension) [μ.IsMulLeftInvariant]
    (h : G.Extension → ℂ) (hh : Integrable h μ) :
    ∃ g : B → ℂ, Integrable g (μ.map (projection G)) ∧
      (∫ x, g x ∂μ.map (projection G)) = ∫ y, h y ∂μ ∧
      ∀ y, g (projection G y) = (Fintype.card A : ℂ)⁻¹ * ∑ z, h (inl G z * y) := by
  let g := fun x => (Fintype.card A : ℂ)⁻¹ * ∑ z, h (inl G z * sectionMap G x)
  have he (y : G.Extension) : g (projection G y) =
      (Fintype.card A : ℂ)⁻¹ * ∑ z, h (inl G z * y) := by
    dsimp only [g]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulRight y.left) (fun z => h (inl G z * sectionMap G (projection G y)))]
    apply Finset.sum_congr rfl
    intro z _
    change h (inl G (z * y.left) * sectionMap G y.right) = _
    rw [map_mul, mul_assoc, inl_mul_sectionMap]
  have hint (z : A) : Integrable (fun y => h (inl G z * y)) μ :=
    (measurePreserving_mul_left μ (inl G z)).integrable_comp_of_integrable hh
  have hf : Integrable (g ∘ projection G) μ := by
    simp only [Function.comp_def, he]
    exact (integrable_finsetSum _ fun z _ => hint z).const_mul _
  have : Countable (projection G).ker := by
    rw [← range_inl_eq_ker_projection]
    exact Set.countable_range (inl G) |>.to_subtype
  have hg := integrable_downstairs _ hp (projection_surjective G) μ hf
  refine ⟨g, hg, ?_, he⟩
  rw [integral_map hp.aemeasurable hg.aestronglyMeasurable]
  simp only [he]
  rw [integral_const_mul, integral_finsetSum _ fun z _ => hint z]
  simp only [integral_mul_left_eq_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero (α := A)) _


theorem average_covariant (ε : A →* ℂˣ) (ft : G.Extension → ℂ) (z : A) (u : G.Extension) :
    (Fintype.card A : ℂ)⁻¹ * (∑ a, (ε a : ℂ) * ft (inl G a * (inl G z * u))) =
      (ε z : ℂ)⁻¹ * ((Fintype.card A : ℂ)⁻¹ * ∑ a, (ε a : ℂ) * ft (inl G a * u)) := by
  rw [mul_left_comm (ε z : ℂ)⁻¹, ← Equiv.sum_comp (Equiv.mulRight z)
    (fun a => (ε a : ℂ) * ft (inl G a * u)), Finset.mul_sum _ _ (ε z : ℂ)⁻¹]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp only [Equiv.coe_mulRight, map_mul, Units.val_mul, mul_assoc]
  rw [mul_left_comm (ε z : ℂ)⁻¹, inv_mul_cancel_left₀ (Units.ne_zero _)]

theorem average_product (ε : A →* ℂˣ) (ft Θ : G.Extension → ℂ) (x : G.Extension) (b : ℂ)
    (h : ∀ a, Θ (inl G a * x) = (ε a : ℂ) * b) :
    (Fintype.card A : ℂ)⁻¹ * (∑ a, ft (inl G a * x) * Θ (inl G a * x)) =
      b * ((Fintype.card A : ℂ)⁻¹ * ∑ a, (ε a : ℂ) * ft (inl G a * x)) := by
  rw [mul_left_comm b, Finset.mul_sum _ _ b]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [h]
  ring

end Langlands.KazhdanPatterson.RankTwoMatching
