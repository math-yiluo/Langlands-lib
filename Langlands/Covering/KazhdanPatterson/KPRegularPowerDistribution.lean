import Langlands.Covering.KazhdanPatterson.KPRegularPowerWeights
import Langlands.JacquetLanglands.LocalCharacter

/-! # Evaluation of a distribution over regular power fibers -/

noncomputable section

namespace Langlands.KazhdanPatterson

open JacquetLanglands Filter HarmonicAnalysis MeasureTheory Set _root_.Topology

private theorem evaluate_pieces {X ι : Type} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [Fintype ι] (μ : Measure X) (Θ : Distribution X)
    (D : ι → Set X) (ho : ∀ i, IsOpen (D i)) (hc : ∀ i, IsCompact (D i))
    (hd : Pairwise (fun i j => Disjoint (D i) (D j))) (a b : ι → ℂ)
    (hb : ∀ i, ∀ g : SchwartzBruhat X, Function.support g ⊆ D i → Θ g = b i * ∫ z, g z ∂μ)
    (f : SchwartzBruhat X) (hf : ∀ i, ∀ z ∈ D i, f z = a i)
    (hz : ∀ z ∉ ⋃ i, D i, f z = 0) :
    Θ f = ∑ i, a i * (b i * (μ.real (D i) : ℂ)) := by
  classical
  have hcl (i : ι) : IsClopen (D i) := ⟨(hc i).isClosed, ho i⟩
  let g (i : ι) := Hecke.TestFunction.characteristic (hcl i) (hc i)
  have he : f = ∑ i, a i • g i := by
    apply Subtype.ext
    funext z
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul, g, Hecke.TestFunction.characteristic_apply]
    by_cases h : z ∈ ⋃ i, D i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      rw [Finset.sum_eq_single i, indicator_of_mem hi, mul_one]
      · exact hf i z hi
      · intro j _ hji
        rw [indicator_of_notMem (fun hj => disjoint_left.mp (hd hji) hj hi), mul_zero]
      · simp
    · rw [show f.val z = 0 from hz z h]
      symm
      apply Finset.sum_eq_zero
      intro i _
      rw [indicator_of_notMem (fun hi => h (mem_iUnion.mpr ⟨i, hi⟩)), mul_zero]
  rw [he, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, hb i (g i) (Hecke.TestFunction.support_characteristic _ _).subset]
  have hi : ∫ z, g i z ∂μ = (μ.real (D i) : ℂ) := by
    change ∫ z, (D i).indicator (fun _ => (1 : ℂ)) z ∂μ = _
    rw [integral_indicator_const _ (ho i).measurableSet]
    simp
  rw [hi]

/-- The pullback of a compact open indicator with a Weyl quotient and a
coefficient locally constant at the roots can be evaluated from the local
values of the distribution at those roots. -/
def KPRegularPowerDistributionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {r n : ℕ}, (n : F) ≠ 0 → ∀ (y : GeneralLinear r F), IsRegularSemisimple y →
    ∀ [MeasurableSpace (GeneralLinear r F)] [BorelSpace (GeneralLinear r F)]
      (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      (Θ : Distribution (GeneralLinear r F)) (a b : GeneralLinear r F → ℂ),
    (∀ t, t ^ n = y → ∀ᶠ z in 𝓝 t, a z = a t) →
    (∀ t, t ^ n = y → HasLocalValue μ Θ t (b t)) →
    ∃ V ∈ 𝓝 y, ∀ B : Set (GeneralLinear r F), IsOpen B → IsCompact B → B ⊆ V →
    ∀ f : SchwartzBruhat (GeneralLinear r F),
    (∀ z, f z = B.indicator (fun u => (kpWeylDiscriminantFactor u : ℂ) * a z /
      (kpWeylDiscriminantFactor z : ℂ)) (z ^ n)) →
    (kpWeylDiscriminantFactor y : ℂ) *
      (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r * Θ f =
      (μ.real B : ℂ) * ∑ᶠ (t : GeneralLinear r F) (_ : t ^ n = y),
        (kpWeylDiscriminantFactor t : ℂ) * b t * a t

theorem kpRegularPowerDistribution : KPRegularPowerDistributionStatement := by
  classical
  intro F _ _ _ _ _ r n hn y hy _ _ μ _ _ Θ a b ha hb
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  let I := {t : GeneralLinear r F // t ^ n = y}
  choose U hu htu hΘ using fun t : I => hb t.val t.property
  let W (t : I) := {z | z ∈ U t ∧ a z = a t.val ∧
    kpWeylDiscriminantFactor z = kpWeylDiscriminantFactor t.val ∧
    kpWeylDiscriminantFactor (z ^ n) = kpWeylDiscriminantFactor y}
  have hw (t : I) : W t ∈ 𝓝 t.val := by
    have ht : IsRegularSemisimple (t.val ^ n) := by rw [t.property]; exact hy
    have hp : Tendsto (fun z : GeneralLinear r F => z ^ n) (𝓝 t.val) (𝓝 y) :=
      by simpa only [t.property] using (show Tendsto (fun z : GeneralLinear r F => z ^ n)
        (𝓝 t.val) (𝓝 (t.val ^ n)) from (continuous_id'.pow n).tendsto t.val)
    exact inter_mem ((hu t).mem_nhds (htu t)) (inter_mem (ha t.val t.property)
      (inter_mem (kpWeylFactor_regular (kpRegular_of_regular_pow ht)).2
        (hp.eventually (kpWeylFactor_regular hy).2)))
  obtain ⟨hfin, V, hv, hV⟩ := kpRegularPowerWeights hn y hy μ W hw
  let : Fintype I := hfin.fintype
  refine ⟨V, hv, ?_⟩
  intro B hB hBc hs f hf
  obtain ⟨D, he, hd, hD⟩ := hV B hB hBc hs
  let c (t : I) := (kpWeylDiscriminantFactor y : ℂ) * a t.val / (kpWeylDiscriminantFactor t.val : ℂ)
  have hpiece : Θ f = ∑ t : I, c t * (b t.val * (μ.real (D t) : ℂ)) := by
    refine evaluate_pieces μ Θ D (fun t => (hD t).1) (fun t => (hD t).2.1) hd c
      (fun t => b t.val) ?_ f ?_ ?_
    · exact fun t g hg => hΘ t g (fun z hz => ((hD t).2.2.1 (hg hz)).1)
    · intro t z hz
      have hm : z ^ n ∈ B := show z ∈ (· ^ n) ⁻¹' B by rw [he]; exact mem_iUnion.mpr ⟨t, hz⟩
      obtain ⟨_, haz, hdz, hdy⟩ := (hD t).2.2.1 hz
      rw [hf, indicator_of_mem hm, haz, hdz, hdy]
    · intro z hz
      rw [← he] at hz
      rw [hf, indicator_of_notMem (show z ^ n ∉ B from hz)]
  rw [hpiece, ← finsum_subtype_eq_finsum_cond (fun t : GeneralLinear r F => t ^ n = y),
    finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold c
  linear_combination b t.val * a t.val * (hD t).2.2.2

end Langlands.KazhdanPatterson
