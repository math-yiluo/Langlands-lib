import Mathlib.MeasureTheory.Integral.Pi
import Langlands.BaseChange.FiniteAlgebraUnits
import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPiStatement

/-! # Self-dual measures and unit Haar measures on finite products of algebras: proof

This file proves `SelfDualPiStatement` (`selfDualPi`).

* Self-dual measures: for the orthogonal sum of pairings, the Fourier transform of a product of
  functions of the coordinates is the product of the Fourier transforms
  (`bicharacterFourier_piBilinForm`, `bicharacterFourier_prodBilinForm`). Testing double Fourier
  inversion for the product measure on the indicator of a product of compact open subgroups
  shows that its inversion constant is `1` (`eq_selfDualMeasure_of_apply_zero`), so it is the
  self-dual measure (`pairingSelfDualMeasure_pi`, `pairingSelfDualMeasure_prod`).
* Unit Haar measures: the modulus of left multiplication on a product ring is the product of the
  moduli (`distribHaarChar_pi`, `distribHaarChar_prod`); restriction to the units commutes with
  products (`map_comap_unitsVal_pi`, `map_comap_unitsVal_prod`); and a product of measures with
  densities is the product measure with the product density (`pi_withDensity`, via the Tonelli
  formula `lintegral_fintype_prod_eq_prod`). Together these give `map_unitHaarOfAdditive_pi` and
  `map_unitHaarOfAdditive_prod`.
-/

noncomputable section

universe u₁ u₂ u₃ u₄

open MeasureTheory Measure Set Filter Topology
open scoped NNReal ENNReal Pointwise

namespace Langlands.HarmonicAnalysis.UnitConjugation

/-! ### Lebesgue integrals and densities on finite products -/

section Lintegral

set_option backward.isDefEq.respectTransparency false in
/-- Tonelli's theorem for a product of nonnegative functions of the coordinates, for `Fin n`. -/
theorem lintegral_fin_nat_prod_eq_prod {n : ℕ} {E : Fin n → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (f : (i : Fin n) → E i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : Fin n) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n n_ih =>
      calc
        _ = ∫⁻ x : E 0 × ((i : Fin n) → E (Fin.succ i)),
            f 0 x.1 * ∏ i : Fin n, f (Fin.succ i) (x.2 i)
            ∂((μ 0).prod (Measure.pi (fun i ↦ μ i.succ))) := by
          rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
            (MeasurableEquiv.measurableEmbedding _)]
          simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
            Fin.zero_succAbove, cast_eq, Fin.cons_zero]
        _ = (∫⁻ x, f 0 x ∂μ 0) * ∫⁻ y : (i : Fin n) → E (Fin.succ i),
            ∏ i : Fin n, f (Fin.succ i) (y i) ∂(Measure.pi fun i ↦ μ i.succ) := by
          refine lintegral_prod_mul (μ := μ 0) (ν := Measure.pi fun i : Fin n ↦ μ i.succ)
            (f := f 0) (g := fun y : (i : Fin n) → E (Fin.succ i) =>
              ∏ i : Fin n, f (Fin.succ i) (y i)) (hf 0).aemeasurable ?_
          exact (Finset.measurable_prod _ fun i _ =>
            (hf i.succ).comp (measurable_pi_apply i)).aemeasurable
        _ = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
          rw [n_ih (fun i => f i.succ) (fun i => hf i.succ), Fin.prod_univ_succ]

/-- Tonelli's theorem for a product of nonnegative functions of the coordinates of a finite
product. -/
theorem lintegral_fintype_prod_eq_prod {ι : Type*} [Fintype ι] {E : ι → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : ι) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (f : (i : ι) → E i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : ι) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  let e := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft _ e).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  exact lintegral_fin_nat_prod_eq_prod _ fun i => hf _

/-- The product of measures with densities is the product measure with the product density. -/
theorem pi_withDensity {ι : Type*} [Fintype ι] {E : ι → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} (ν : (i : ι) → Measure (E i)) [∀ i, SigmaFinite (ν i)]
    (g : (i : ι) → E i → ℝ≥0∞) (hg : ∀ i, Measurable (g i))
    [∀ i, SigmaFinite ((ν i).withDensity (g i))] :
    Measure.pi (fun i => (ν i).withDensity (g i)) =
      (Measure.pi ν).withDensity fun x => ∏ i, g i (x i) := by
  classical
  refine pi_eq fun s hs => ?_
  have hS : MeasurableSet (univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hS, ← lintegral_indicator hS]
  have hind : (univ.pi s).indicator (fun x => ∏ i, g i (x i)) =
      fun x => ∏ i, (s i).indicator (g i) (x i) := by
    funext x
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hx]
      simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [hind, lintegral_fintype_prod_eq_prod _ fun i => (hg i).indicator (hs i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), lintegral_indicator (hs i)]

/-- The image of a measure with density under a measurable equivalence. -/
theorem map_withDensity_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) (f : α → ℝ≥0∞) :
    (μ.withDensity f).map e = (μ.map e).withDensity (f ∘ e.symm) := by
  ext s hs
  rw [map_apply e.measurable hs, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs,
    e.restrict_map, lintegral_map_equiv]
  simp

/-- The pullback of a σ-finite measure along a measurable embedding is σ-finite. -/
theorem sigmaFinite_comap_of_measurableEmbedding {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {f : α → β} (hf : MeasurableEmbedding f) (μ : Measure β)
    [SigmaFinite μ] : SigmaFinite (μ.comap f) := by
  refine ⟨⟨⟨fun n => f ⁻¹' spanningSets μ n, fun _ => trivial, fun n => ?_, ?_⟩⟩⟩
  · rw [hf.comap_apply]
    exact (measure_mono (image_preimage_subset _ _)).trans_lt (measure_spanningSets_lt_top μ n)
  · rw [← preimage_iUnion, iUnion_spanningSets, preimage_univ]

end Lintegral

/-! ### The left-multiplication modulus -/

section Modulus

variable {C : Type*} [Ring C] [TopologicalSpace C] [IsTopologicalRing C] [LocallyCompactSpace C]

/-- If `C` has a compact open additive subgroup `L`, then units close to `1` map `L` onto itself,
so left multiplication by them has modulus `1`. -/
theorem eventually_distribHaarChar_eq_one (L : AddSubgroup C) (hLc : IsCompact (L : Set C))
    (hLo : IsOpen (L : Set C)) : ∀ᶠ g in 𝓝 (1 : Cˣ), distribHaarChar C g = 1 := by
  borelize C
  have hmul : ∀ᶠ c in 𝓝 (1 : C), ∀ x ∈ (L : Set C), c * x ∈ (L : Set C) := by
    refine hLc.eventually_forall_of_forall_eventually fun x hx => ?_
    have hc : ContinuousAt (fun p : C × C => p.1 * p.2) ((1 : C), x) :=
      continuous_mul.continuousAt
    exact hc.preimage_mem_nhds (hLo.mem_nhds (by simpa using hx))
  have hval : Tendsto (fun g : Cˣ => (g : C)) (𝓝 1) (𝓝 1) := by
    simpa using Units.continuous_val.tendsto (1 : Cˣ)
  have hinv : Tendsto (fun g : Cˣ => ((g⁻¹ : Cˣ) : C)) (𝓝 1) (𝓝 1) := by
    simpa using Units.continuous_coe_inv.tendsto (1 : Cˣ)
  filter_upwards [hval.eventually hmul, hinv.eventually hmul] with g hg hg'
  have hs : g • (L : Set C) = L := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, hx, rfl⟩
      simpa using hg x hx
    · refine ⟨((g⁻¹ : Cˣ) : C) * x, hg' x hx, ?_⟩
      simp
  let μ : Measure C := addHaar
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := μ) (s := (L : Set C))
    (hLo.measure_pos μ ⟨0, L.zero_mem⟩).ne' hLc.measure_lt_top.ne ?_
  rw [hs, ENNReal.coe_one, one_mul]

/-- With a compact open additive subgroup, the modulus of left multiplication is locally
constant on the units. -/
theorem isLocallyConstant_distribHaarChar (L : AddSubgroup C) (hLc : IsCompact (L : Set C))
    (hLo : IsOpen (L : Set C)) : IsLocallyConstant (distribHaarChar C : Cˣ → ℝ≥0) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun g₀ => ?_
  have ht : Tendsto (fun g : Cˣ => g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) :=
    (continuous_const_mul g₀⁻¹).tendsto' g₀ 1 (by simp)
  filter_upwards [ht.eventually (eventually_distribHaarChar_eq_one L hLc hLo)] with g hg
  have hg₀ : g = g₀ * (g₀⁻¹ * g) := (mul_inv_cancel_left g₀ g).symm
  rw [hg₀, map_mul, hg, mul_one]

/-- The density `g ↦ (distribHaarChar C g)⁻¹` of the unit Haar measure is measurable. -/
theorem measurable_inv_distribHaarChar [CompactOpenExhaustion C] [MeasurableSpace Cˣ]
    [BorelSpace Cˣ] :
    Measurable fun g : Cˣ => ((distribHaarChar C g : ℝ≥0) : ℝ≥0∞)⁻¹ := by
  obtain ⟨L, hLc, hLo, -⟩ := CompactOpenExhaustion.exists_superset (∅ : Set C) isCompact_empty
  exact ((isLocallyConstant_distribHaarChar L hLc hLo).comp
    fun r : ℝ≥0 => (r : ℝ≥0∞)⁻¹).continuous.measurable

/-- The unit Haar measure of a σ-finite measure is σ-finite. -/
theorem sigmaFinite_unitHaarOfAdditive [MeasurableSpace C] [MeasurableSpace Cˣ]
    (hval : MeasurableEmbedding (Units.val : Cˣ → C)) (μ : Measure C) [SigmaFinite μ] :
    SigmaFinite (unitHaarOfAdditive C μ) := by
  have := sigmaFinite_comap_of_measurableEmbedding hval μ
  exact SigmaFinite.withDensity_of_ne_top' fun g =>
    ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 distribHaarChar_pos.ne')

end Modulus

section ModulusProduct

/-- The modulus of left multiplication on a finite product of rings is the product of the
moduli of the components. -/
theorem distribHaarChar_pi {ι : Type*} [Fintype ι] {C : ι → Type*} [∀ i, Ring (C i)]
    [∀ i, TopologicalSpace (C i)] [∀ i, IsTopologicalRing (C i)]
    [∀ i, LocallyCompactSpace (C i)] [∀ i, SecondCountableTopology (C i)]
    [LocallyCompactSpace (∀ i, C i)] (u : (∀ i, C i)ˣ) :
    distribHaarChar (∀ i, C i) u = ∏ i, distribHaarChar (C i) (MulEquiv.piUnits u i) := by
  classical
  let _ : ∀ i, MeasurableSpace (C i) := fun i => borel (C i)
  have : ∀ i, BorelSpace (C i) := fun i => ⟨rfl⟩
  let ν : ∀ i, Measure (C i) := fun _ => addHaar
  choose K hKc hKn using fun i => exists_compact_mem_nhds (0 : C i)
  have hs0 : Measure.pi ν (univ.pi K) ≠ 0 := by
    rw [pi_pi]
    exact Finset.prod_ne_zero_iff.2 fun i _ => (measure_pos_of_mem_nhds (ν i) (hKn i)).ne'
  have hsT : Measure.pi ν (univ.pi K) ≠ ∞ := by
    rw [pi_pi]
    exact ENNReal.prod_ne_top fun i _ => (hKc i).measure_lt_top.ne
  have hus : u • univ.pi K = univ.pi fun i => MulEquiv.piUnits u i • K i := by
    ext x
    simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_pi, mem_univ, true_implies]
    rfl
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := Measure.pi ν) hs0 hsT ?_
  rw [hus, pi_pi, pi_pi, ENNReal.ofNNReal_finsetProd, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (distribHaarChar_mul (ν i) _ (K i)).symm

/-- The modulus of left multiplication on a product of two rings is the product of the
moduli of the components. -/
theorem distribHaarChar_prod {C₁ C₂ : Type*} [Ring C₁] [Ring C₂] [TopologicalSpace C₁]
    [TopologicalSpace C₂] [IsTopologicalRing C₁] [IsTopologicalRing C₂]
    [LocallyCompactSpace C₁] [LocallyCompactSpace C₂] [SecondCountableTopology C₁]
    [SecondCountableTopology C₂] (u : (C₁ × C₂)ˣ) :
    distribHaarChar (C₁ × C₂) u =
      distribHaarChar C₁ (MulEquiv.prodUnits u).1 *
        distribHaarChar C₂ (MulEquiv.prodUnits u).2 := by
  borelize C₁ C₂
  let ν₁ : Measure C₁ := addHaar
  let ν₂ : Measure C₂ := addHaar
  obtain ⟨K₁, hK₁c, hK₁n⟩ := exists_compact_mem_nhds (0 : C₁)
  obtain ⟨K₂, hK₂c, hK₂n⟩ := exists_compact_mem_nhds (0 : C₂)
  have hs0 : ν₁.prod ν₂ (K₁ ×ˢ K₂) ≠ 0 := by
    rw [prod_prod]
    exact mul_ne_zero (measure_pos_of_mem_nhds ν₁ hK₁n).ne' (measure_pos_of_mem_nhds ν₂ hK₂n).ne'
  have hsT : ν₁.prod ν₂ (K₁ ×ˢ K₂) ≠ ∞ := by
    rw [prod_prod]
    exact ENNReal.mul_ne_top hK₁c.measure_lt_top.ne hK₂c.measure_lt_top.ne
  have hus : u • (K₁ ×ˢ K₂) =
      ((MulEquiv.prodUnits u).1 • K₁) ×ˢ ((MulEquiv.prodUnits u).2 • K₂) := by
    ext x
    simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_prod]
    rfl
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := ν₁.prod ν₂) hs0 hsT ?_
  rw [hus, prod_prod, prod_prod, ← distribHaarChar_mul ν₁, ← distribHaarChar_mul ν₂,
    ENNReal.coe_mul]
  ring

end ModulusProduct

/-! ### Unit Haar measures on products -/

section UnitsPi

variable {ι : Type*} [Fintype ι] {C : ι → Type*} [∀ i, Ring (C i)] [∀ i, TopologicalSpace (C i)]
  [∀ i, IsTopologicalRing (C i)] [∀ i, LocallyCompactSpace (C i)]
  [∀ i, SecondCountableTopology (C i)] [∀ i, MeasurableSpace (C i)] [∀ i, BorelSpace (C i)]
  [∀ i, MeasurableSpace (C i)ˣ] [∀ i, BorelSpace (C i)ˣ]
  [MeasurableSpace (∀ i, C i)ˣ] [BorelSpace (∀ i, C i)ˣ]

omit [∀ i, IsTopologicalRing (C i)] [∀ i, LocallyCompactSpace (C i)] in
/-- Restricting a product measure to the units of the product ring corresponds, under
`MulEquiv.piUnits`, to the product of the restrictions to the units of the factors. -/
theorem map_comap_unitsVal_pi (hval : IsOpenEmbedding (Units.val : (∀ i, C i)ˣ → ∀ i, C i))
    (hvali : ∀ i, IsOpenEmbedding (Units.val : (C i)ˣ → C i)) (μ : ∀ i, Measure (C i))
    [∀ i, SigmaFinite (μ i)] :
    ((Measure.pi μ).comap Units.val).map (MulEquiv.piUnits : (∀ i, C i)ˣ → ∀ i, (C i)ˣ) =
      Measure.pi fun i => (μ i).comap Units.val := by
  have := fun i => sigmaFinite_comap_of_measurableEmbedding (hvali i).measurableEmbedding (μ i)
  have hP : Measurable (MulEquiv.piUnits : (∀ i, C i)ˣ → ∀ i, (C i)ˣ) :=
    Measurable.of_eval fun i =>
      ((continuous_apply i).comp
        (ContinuousMulEquiv.piUnits : (∀ i, C i)ˣ ≃ₜ* ∀ i, (C i)ˣ).continuous).measurable
  symm
  refine pi_eq fun t ht => ?_
  rw [map_apply hP (MeasurableSet.univ_pi ht), hval.measurableEmbedding.comap_apply]
  have himg : Units.val '' ((MulEquiv.piUnits : (∀ i, C i)ˣ → ∀ i, (C i)ˣ) ⁻¹' univ.pi t) =
      univ.pi fun i => Units.val '' t i := by
    ext x
    simp only [mem_image, mem_preimage, Set.mem_pi, mem_univ, true_implies]
    constructor
    · rintro ⟨u, hu, rfl⟩ i
      exact ⟨MulEquiv.piUnits u i, hu i, rfl⟩
    · intro hx
      choose v hv hvx using hx
      refine ⟨MulEquiv.piUnits.symm v, fun i => ?_, ?_⟩
      · simpa using hv i
      · funext i
        exact hvx i
  rw [himg, pi_pi]
  exact Finset.prod_congr rfl fun i _ => ((hvali i).measurableEmbedding.comap_apply _ _).symm

/-- **Unit Haar measures on a finite product.** Under `(∏ C i)ˣ ≃ ∏ (C i)ˣ`, the unit Haar
measure of a product of σ-finite measures is the product of the unit Haar measures. -/
theorem map_unitHaarOfAdditive_pi [∀ i, CompactOpenExhaustion (C i)]
    [LocallyCompactSpace (∀ i, C i)]
    (hval : IsOpenEmbedding (Units.val : (∀ i, C i)ˣ → ∀ i, C i))
    (hvali : ∀ i, IsOpenEmbedding (Units.val : (C i)ˣ → C i)) (μ : ∀ i, Measure (C i))
    [∀ i, SigmaFinite (μ i)] :
    (unitHaarOfAdditive (∀ i, C i) (Measure.pi μ)).map MulEquiv.piUnits =
      Measure.pi fun i => unitHaarOfAdditive (C i) (μ i) := by
  have : ∀ i, SecondCountableTopology (C i)ˣ := fun i =>
    (hvali i).isEmbedding.secondCountableTopology
  have := fun i => sigmaFinite_comap_of_measurableEmbedding (hvali i).measurableEmbedding (μ i)
  have : ∀ i, SigmaFinite (((μ i).comap Units.val).withDensity
      fun g : (C i)ˣ => ((distribHaarChar (C i) g : ℝ≥0) : ℝ≥0∞)⁻¹) := fun i =>
    sigmaFinite_unitHaarOfAdditive (hvali i).measurableEmbedding (μ i)
  let E : (∀ i, C i)ˣ ≃ᵐ ∀ i, (C i)ˣ :=
    (ContinuousMulEquiv.piUnits : (∀ i, C i)ˣ ≃ₜ* ∀ i, (C i)ˣ).toHomeomorph.toMeasurableEquiv
  have hE : (E : (∀ i, C i)ˣ → ∀ i, (C i)ˣ) = MulEquiv.piUnits := rfl
  rw [← hE]
  unfold unitHaarOfAdditive
  rw [map_withDensity_measurableEquiv, hE, map_comap_unitsVal_pi hval hvali μ,
    pi_withDensity (fun i => (μ i).comap Units.val)
      (fun i g => ((distribHaarChar (C i) g : ℝ≥0) : ℝ≥0∞)⁻¹)
      (fun i => measurable_inv_distribHaarChar)]
  congr 1
  funext v
  have hv : MulEquiv.piUnits (E.symm v) = v := MulEquiv.apply_symm_apply MulEquiv.piUnits v
  have hne : ∀ i, distribHaarChar (C i) (v i) ≠ 0 := fun i => distribHaarChar_pos.ne'
  simp only [Function.comp_apply]
  rw [distribHaarChar_pi, hv, ← ENNReal.coe_inv (Finset.prod_ne_zero_iff.2 fun i _ => hne i),
    ← Finset.prod_inv_distrib, ENNReal.ofNNReal_finsetProd]
  exact Finset.prod_congr rfl fun i _ => ENNReal.coe_inv (hne i)

end UnitsPi

section UnitsProd

variable {C₁ C₂ : Type*} [Ring C₁] [Ring C₂] [TopologicalSpace C₁] [TopologicalSpace C₂]
  [IsTopologicalRing C₁] [IsTopologicalRing C₂] [LocallyCompactSpace C₁] [LocallyCompactSpace C₂]
  [SecondCountableTopology C₁] [SecondCountableTopology C₂]
  [MeasurableSpace C₁] [BorelSpace C₁] [MeasurableSpace C₂] [BorelSpace C₂]
  [MeasurableSpace C₁ˣ] [BorelSpace C₁ˣ] [MeasurableSpace C₂ˣ] [BorelSpace C₂ˣ]
  [MeasurableSpace (C₁ × C₂)ˣ] [BorelSpace (C₁ × C₂)ˣ]

omit [IsTopologicalRing C₁] [IsTopologicalRing C₂] [LocallyCompactSpace C₁]
  [LocallyCompactSpace C₂] in
/-- Restricting a product measure to the units of the product of two rings corresponds, under
`MulEquiv.prodUnits`, to the product of the restrictions to the units of the factors. -/
theorem map_comap_unitsVal_prod (hval : IsOpenEmbedding (Units.val : (C₁ × C₂)ˣ → C₁ × C₂))
    (hval₁ : IsOpenEmbedding (Units.val : C₁ˣ → C₁))
    (hval₂ : IsOpenEmbedding (Units.val : C₂ˣ → C₂)) (μ₁ : Measure C₁) (μ₂ : Measure C₂)
    [SigmaFinite μ₁] [SigmaFinite μ₂] :
    ((μ₁.prod μ₂).comap Units.val).map (MulEquiv.prodUnits : (C₁ × C₂)ˣ → C₁ˣ × C₂ˣ) =
      (μ₁.comap Units.val).prod (μ₂.comap Units.val) := by
  have : SecondCountableTopology C₁ˣ := hval₁.isEmbedding.secondCountableTopology
  have : SecondCountableTopology C₂ˣ := hval₂.isEmbedding.secondCountableTopology
  have := sigmaFinite_comap_of_measurableEmbedding hval₁.measurableEmbedding μ₁
  have := sigmaFinite_comap_of_measurableEmbedding hval₂.measurableEmbedding μ₂
  have hP : Measurable (MulEquiv.prodUnits : (C₁ × C₂)ˣ → C₁ˣ × C₂ˣ) :=
    (Homeomorph.prodUnits : (C₁ × C₂)ˣ ≃ₜ C₁ˣ × C₂ˣ).continuous.measurable
  symm
  refine prod_eq fun s t hs ht => ?_
  rw [map_apply hP (hs.prod ht), hval.measurableEmbedding.comap_apply]
  have himg : Units.val '' ((MulEquiv.prodUnits : (C₁ × C₂)ˣ → C₁ˣ × C₂ˣ) ⁻¹' s ×ˢ t) =
      (Units.val '' s) ×ˢ (Units.val '' t) := by
    ext x
    simp only [mem_image, mem_preimage, Set.mem_prod]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨(MulEquiv.prodUnits u).1, hu.1, rfl⟩, ⟨(MulEquiv.prodUnits u).2, hu.2, rfl⟩⟩
    · rintro ⟨⟨a, ha, hax⟩, ⟨b, hb, hbx⟩⟩
      refine ⟨MulEquiv.prodUnits.symm (a, b), ?_, ?_⟩
      · simpa using And.intro ha hb
      · exact Prod.ext hax hbx
  rw [himg, prod_prod, hval₁.measurableEmbedding.comap_apply,
    hval₂.measurableEmbedding.comap_apply]

/-- **Unit Haar measures on a product of two rings.** Under `(C₁ × C₂)ˣ ≃ C₁ˣ × C₂ˣ`, the unit
Haar measure of a product of σ-finite measures is the product of the unit Haar measures. -/
theorem map_unitHaarOfAdditive_prod [CompactOpenExhaustion C₁] [CompactOpenExhaustion C₂]
    (hval : IsOpenEmbedding (Units.val : (C₁ × C₂)ˣ → C₁ × C₂))
    (hval₁ : IsOpenEmbedding (Units.val : C₁ˣ → C₁))
    (hval₂ : IsOpenEmbedding (Units.val : C₂ˣ → C₂)) (μ₁ : Measure C₁) (μ₂ : Measure C₂)
    [SigmaFinite μ₁] [SigmaFinite μ₂] :
    (unitHaarOfAdditive (C₁ × C₂) (μ₁.prod μ₂)).map MulEquiv.prodUnits =
      (unitHaarOfAdditive C₁ μ₁).prod (unitHaarOfAdditive C₂ μ₂) := by
  have : SecondCountableTopology C₁ˣ := hval₁.isEmbedding.secondCountableTopology
  have : SecondCountableTopology C₂ˣ := hval₂.isEmbedding.secondCountableTopology
  have := sigmaFinite_comap_of_measurableEmbedding hval₁.measurableEmbedding μ₁
  have := sigmaFinite_comap_of_measurableEmbedding hval₂.measurableEmbedding μ₂
  let E : (C₁ × C₂)ˣ ≃ᵐ C₁ˣ × C₂ˣ :=
    (Homeomorph.prodUnits : (C₁ × C₂)ˣ ≃ₜ C₁ˣ × C₂ˣ).toMeasurableEquiv
  have hE : (E : (C₁ × C₂)ˣ → C₁ˣ × C₂ˣ) = MulEquiv.prodUnits := rfl
  rw [← hE]
  unfold unitHaarOfAdditive
  rw [map_withDensity_measurableEquiv, hE, map_comap_unitsVal_prod hval hval₁ hval₂ μ₁ μ₂,
    prod_withDensity measurable_inv_distribHaarChar measurable_inv_distribHaarChar]
  congr 1
  funext z
  have hz : MulEquiv.prodUnits (E.symm z) = z := MulEquiv.apply_symm_apply MulEquiv.prodUnits z
  have h₁ : distribHaarChar C₁ z.1 ≠ 0 := distribHaarChar_pos.ne'
  have h₂ : distribHaarChar C₂ z.2 ≠ 0 := distribHaarChar_pos.ne'
  simp only [Function.comp_apply]
  rw [distribHaarChar_prod, hz, ← ENNReal.coe_inv (mul_ne_zero h₁ h₂), mul_inv,
    ENNReal.coe_mul, ENNReal.coe_inv h₁, ENNReal.coe_inv h₂]

end UnitsProd

/-! ### Self-dual measures on products -/

section SelfDualCriterion

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [CompactOpenExhaustion X]
  [MeasurableSpace X] [BorelSpace X] {e : X → X → ℂ}

/-- A Haar measure for which double Fourier inversion `ℱ_μ ℱ_μ φ (0) = φ (0)` holds for one
Schwartz–Bruhat function `φ` with `φ 0 ≠ 0` is the self-dual measure. -/
theorem eq_selfDualMeasure_of_apply_zero (he : IsSelfDualBicharacter e) (μ : Measure X)
    [μ.IsAddHaarMeasure] {φ : X → ℂ} (hφ : φ ∈ schwartzBruhatSubmodule X) (h0 : φ 0 ≠ 0)
    (h : bicharacterFourier μ e (bicharacterFourier μ e φ) 0 = φ 0) :
    μ = selfDualMeasure e := by
  have h1 := bicharacterFourier_bicharacterFourier_eq he μ hφ 0
  rw [h, neg_zero] at h1
  have hC : (bicharacterFourierConstant μ e : ℂ) = 1 :=
    mul_right_cancel₀ h0 (h1.symm.trans (one_mul _).symm)
  refine (eq_selfDualMeasure_iff he μ).mp fun φ' hφ' x => ?_
  rw [bicharacterFourier_bicharacterFourier_eq he μ hφ' x, hC, one_mul]

end SelfDualCriterion

section PairingProduct

variable {F : Type*} [Field F] [TopologicalSpace F]

/-- For the orthogonal sum of pairings on a finite product, the Fourier transform of a product
of functions of the coordinates is the product of the Fourier transforms. -/
theorem bicharacterFourier_piBilinForm {ι : Type*} [Fintype ι] {C : ι → Type*}
    [∀ i, AddCommGroup (C i)] [∀ i, Module F (C i)] [∀ i, MeasurableSpace (C i)]
    (ψ : UnitaryAdditiveCharacter F) (B : ∀ i, LinearMap.BilinForm F (C i))
    (ν : ∀ i, Measure (C i)) [∀ i, SigmaFinite (ν i)] (f : ∀ i, C i → ℂ) (x : ∀ i, C i) :
    bicharacterFourier (Measure.pi ν) (pairingCharacter ψ (piBilinForm B))
        (fun y => ∏ i, f i (y i)) x =
      ∏ i, bicharacterFourier (ν i) (pairingCharacter ψ (B i)) (f i) (x i) := by
  classical
  simp only [bicharacterFourier_apply]
  rw [← integral_fintype_prod_eq_prod]
  congr 1
  funext y
  have key : ∀ s : Finset ι, ψ.complex (∑ i ∈ s, B i (x i) (y i)) =
      ∏ i ∈ s, ψ.complex (B i (x i) (y i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, AddChar.map_add_eq_mul, ih, Finset.prod_insert ha]
  simp only [pairingCharacter, piBilinForm_apply, key, Finset.prod_mul_distrib]

/-- For the orthogonal sum of two pairings, the Fourier transform of a product of functions of
the two coordinates is the product of the Fourier transforms. -/
theorem bicharacterFourier_prodBilinForm {V W : Type*} [AddCommGroup V] [Module F V]
    [MeasurableSpace V] [AddCommGroup W] [Module F W] [MeasurableSpace W]
    (ψ : UnitaryAdditiveCharacter F) (B₁ : LinearMap.BilinForm F V)
    (B₂ : LinearMap.BilinForm F W) (ν₁ : Measure V) (ν₂ : Measure W) [SigmaFinite ν₁]
    [SigmaFinite ν₂] (f₁ : V → ℂ) (f₂ : W → ℂ) (x : V × W) :
    bicharacterFourier (ν₁.prod ν₂) (pairingCharacter ψ (prodBilinForm B₁ B₂))
        (fun y => f₁ y.1 * f₂ y.2) x =
      bicharacterFourier ν₁ (pairingCharacter ψ B₁) f₁ x.1 *
        bicharacterFourier ν₂ (pairingCharacter ψ B₂) f₂ x.2 := by
  simp only [bicharacterFourier_apply]
  rw [← integral_prod_mul]
  congr 1
  funext y
  simp only [pairingCharacter, prodBilinForm_apply, AddChar.map_add_eq_mul]
  ring

end PairingProduct

section SelfDual

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- **Self-dual measures on a finite product.** The self-dual measure of the orthogonal sum of
symmetric nondegenerate pairings is the product of the self-dual measures. -/
theorem pairingSelfDualMeasure_pi {ι : Type*} [Fintype ι] {C : ι → Type*}
    [∀ i, AddCommGroup (C i)] [∀ i, Module F (C i)] [∀ i, FiniteDimensional F (C i)]
    [∀ i, TopologicalSpace (C i)] [∀ i, IsModuleTopology F (C i)]
    [∀ i, MeasurableSpace (C i)] [∀ i, BorelSpace (C i)]
    (ψ : UnitaryAdditiveCharacter F) (B : ∀ i, LinearMap.BilinForm F (C i))
    (hs : ∀ i, (B i).IsSymm) (hnd : ∀ i, (B i).Nondegenerate) :
    pairingSelfDualMeasure ψ (piBilinForm B) =
      Measure.pi fun i => pairingSelfDualMeasure ψ (B i) := by
  classical
  have : ∀ i, IsTopologicalAddGroup (C i) := fun i =>
    IsModuleTopology.isTopologicalAddGroup F (C i)
  have : ∀ i, IsFiniteDimensionalOverLocalField F (C i) := fun i =>
    ⟨inferInstance, inferInstance⟩
  have : IsFiniteDimensionalOverLocalField F (∀ i, C i) := ⟨inferInstance, inferInstance⟩
  have hse : ∀ i, IsSelfDualBicharacter (pairingCharacter ψ (B i)) := fun i =>
    isSelfDualBicharacter_pairingCharacter ψ (hs i) (hnd i)
  have hS : (piBilinForm B).IsSymm :=
    ⟨fun x y => by
      simp only [piBilinForm_apply]
      exact Finset.sum_congr rfl fun i _ => (hs i).eq _ _⟩
  have hsingle : ∀ (v : ∀ i, C i) (i : ι) (c : C i),
      piBilinForm B (Pi.single i c) v = B i c (v i) ∧
        piBilinForm B v (Pi.single i c) = B i (v i) c := by
    intro v i c
    simp only [piBilinForm_apply]
    constructor
    · rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp),
        Pi.single_eq_same]
    · rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp),
        Pi.single_eq_same]
  have hN : (piBilinForm B).Nondegenerate := by
    refine ⟨fun x hx => funext fun i => (hnd i).1 (x i) fun c => ?_,
      fun y hy => funext fun i => (hnd i).2 (y i) fun c => ?_⟩
    · rw [← (hsingle x i c).2]
      exact hx _
    · rw [← (hsingle y i c).1]
      exact hy _
  have he := isSelfDualBicharacter_pairingCharacter ψ hS hN
  unfold pairingSelfDualMeasure
  have : ∀ i, (selfDualMeasure (pairingCharacter ψ (B i))).IsAddHaarMeasure := fun i =>
    isAddHaarMeasure_selfDualMeasure (hse i)
  choose L hLc hLo _ using fun i =>
    CompactOpenExhaustion.exists_superset (∅ : Set (C i)) isCompact_empty
  let f : ∀ i, C i → ℂ := fun i => (L i : Set (C i)).indicator fun _ => 1
  have hf : ∀ i, f i ∈ schwartzBruhatSubmodule (C i) := fun i =>
    indicator_one_mem_schwartzBruhatSubmodule (L i) (hLc i) (hLo i)
  have hΦ : (fun y : ∀ i, C i => ∏ i, f i (y i)) =
      ((AddSubgroup.pi univ L : AddSubgroup (∀ i, C i)) : Set (∀ i, C i)).indicator
        fun _ => 1 := by
    funext y
    by_cases hy : ∀ i, y i ∈ L i
    · rw [Set.indicator_of_mem (by simpa [AddSubgroup.mem_pi] using hy)]
      exact Finset.prod_eq_one fun i _ => Set.indicator_of_mem (hy i) _
    · obtain ⟨i, hi⟩ := not_forall.1 hy
      rw [Set.indicator_of_notMem (by simpa [AddSubgroup.mem_pi] using ⟨i, hi⟩)]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
  have hΦm : (fun y : ∀ i, C i => ∏ i, f i (y i)) ∈ schwartzBruhatSubmodule (∀ i, C i) := by
    rw [hΦ]
    refine indicator_one_mem_schwartzBruhatSubmodule _ ?_ ?_
    · rw [AddSubgroup.coe_pi]
      exact isCompact_univ_pi hLc
    · rw [AddSubgroup.coe_pi]
      exact isOpen_set_pi finite_univ fun i _ => hLo i
  symm
  refine eq_selfDualMeasure_of_apply_zero he _ hΦm ?_ ?_
  · exact Finset.prod_ne_zero_iff.2 fun i _ => by simp [f]
  · have hF : bicharacterFourier (Measure.pi fun i => selfDualMeasure (pairingCharacter ψ (B i)))
          (pairingCharacter ψ (piBilinForm B)) (fun y => ∏ i, f i (y i)) =
        fun x => ∏ i, bicharacterFourier (selfDualMeasure (pairingCharacter ψ (B i)))
          (pairingCharacter ψ (B i)) (f i) (x i) :=
      funext (bicharacterFourier_piBilinForm ψ B _ f)
    rw [hF, bicharacterFourier_piBilinForm ψ B _
      (fun i => bicharacterFourier (selfDualMeasure (pairingCharacter ψ (B i)))
        (pairingCharacter ψ (B i)) (f i)) 0]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [bicharacterFourier_bicharacterFourier_selfDualMeasure (hse i) (hf i), Pi.zero_apply,
      neg_zero]

/-- **Self-dual measures on a product of two spaces.** The self-dual measure of the orthogonal
sum of two symmetric nondegenerate pairings is the product of the self-dual measures. -/
theorem pairingSelfDualMeasure_prod {V W : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [TopologicalSpace V] [IsModuleTopology F V] [MeasurableSpace V]
    [BorelSpace V] [AddCommGroup W] [Module F W] [FiniteDimensional F W] [TopologicalSpace W]
    [IsModuleTopology F W] [MeasurableSpace W] [BorelSpace W]
    (ψ : UnitaryAdditiveCharacter F) (B₁ : LinearMap.BilinForm F V)
    (B₂ : LinearMap.BilinForm F W) (hs₁ : B₁.IsSymm) (hs₂ : B₂.IsSymm)
    (hnd₁ : B₁.Nondegenerate) (hnd₂ : B₂.Nondegenerate) :
    pairingSelfDualMeasure ψ (prodBilinForm B₁ B₂) =
      (pairingSelfDualMeasure ψ B₁).prod (pairingSelfDualMeasure ψ B₂) := by
  have := IsModuleTopology.isTopologicalAddGroup F V
  have := IsModuleTopology.isTopologicalAddGroup F W
  have : IsFiniteDimensionalOverLocalField F V := ⟨inferInstance, inferInstance⟩
  have : IsFiniteDimensionalOverLocalField F W := ⟨inferInstance, inferInstance⟩
  have : IsFiniteDimensionalOverLocalField F (V × W) := ⟨inferInstance, inferInstance⟩
  have he₁ := isSelfDualBicharacter_pairingCharacter ψ hs₁ hnd₁
  have he₂ := isSelfDualBicharacter_pairingCharacter ψ hs₂ hnd₂
  have hS : (prodBilinForm B₁ B₂).IsSymm :=
    ⟨fun x y => by rw [prodBilinForm_apply, prodBilinForm_apply, hs₁.eq, hs₂.eq]⟩
  have hN : (prodBilinForm B₁ B₂).Nondegenerate := by
    refine ⟨fun x hx => Prod.ext (hnd₁.1 x.1 fun c => ?_) (hnd₂.1 x.2 fun c => ?_),
      fun y hy => Prod.ext (hnd₁.2 y.1 fun c => ?_) (hnd₂.2 y.2 fun c => ?_)⟩
    · simpa [prodBilinForm_apply] using hx (c, 0)
    · simpa [prodBilinForm_apply] using hx (0, c)
    · simpa [prodBilinForm_apply] using hy (c, 0)
    · simpa [prodBilinForm_apply] using hy (0, c)
  have he := isSelfDualBicharacter_pairingCharacter ψ hS hN
  unfold pairingSelfDualMeasure
  have := isAddHaarMeasure_selfDualMeasure he₁
  have := isAddHaarMeasure_selfDualMeasure he₂
  obtain ⟨L₁, hL₁c, hL₁o, -⟩ := CompactOpenExhaustion.exists_superset (∅ : Set V) isCompact_empty
  obtain ⟨L₂, hL₂c, hL₂o, -⟩ := CompactOpenExhaustion.exists_superset (∅ : Set W) isCompact_empty
  let f₁ : V → ℂ := (L₁ : Set V).indicator fun _ => 1
  let f₂ : W → ℂ := (L₂ : Set W).indicator fun _ => 1
  have hf₁ : f₁ ∈ schwartzBruhatSubmodule V :=
    indicator_one_mem_schwartzBruhatSubmodule L₁ hL₁c hL₁o
  have hf₂ : f₂ ∈ schwartzBruhatSubmodule W :=
    indicator_one_mem_schwartzBruhatSubmodule L₂ hL₂c hL₂o
  have hΦ : (fun y : V × W => f₁ y.1 * f₂ y.2) =
      ((L₁.prod L₂ : AddSubgroup (V × W)) : Set (V × W)).indicator fun _ => 1 := by
    funext y
    by_cases h₁ : y.1 ∈ L₁ <;> by_cases h₂ : y.2 ∈ L₂ <;>
      simp [f₁, f₂, AddSubgroup.mem_prod, h₁, h₂]
  have hΦm : (fun y : V × W => f₁ y.1 * f₂ y.2) ∈ schwartzBruhatSubmodule (V × W) := by
    rw [hΦ]
    refine indicator_one_mem_schwartzBruhatSubmodule _ ?_ ?_
    · rw [AddSubgroup.coe_prod]
      exact hL₁c.prod hL₂c
    · rw [AddSubgroup.coe_prod]
      exact hL₁o.prod hL₂o
  symm
  refine eq_selfDualMeasure_of_apply_zero he _ hΦm ?_ ?_
  · simp [f₁, f₂]
  · have hF : bicharacterFourier ((selfDualMeasure (pairingCharacter ψ B₁)).prod
          (selfDualMeasure (pairingCharacter ψ B₂))) (pairingCharacter ψ (prodBilinForm B₁ B₂))
          (fun y => f₁ y.1 * f₂ y.2) =
        fun x => bicharacterFourier (selfDualMeasure (pairingCharacter ψ B₁))
            (pairingCharacter ψ B₁) f₁ x.1 *
          bicharacterFourier (selfDualMeasure (pairingCharacter ψ B₂))
            (pairingCharacter ψ B₂) f₂ x.2 :=
      funext (bicharacterFourier_prodBilinForm ψ B₁ B₂ _ _ f₁ f₂)
    rw [hF, bicharacterFourier_prodBilinForm ψ B₁ B₂ _ _
      (bicharacterFourier (selfDualMeasure (pairingCharacter ψ B₁)) (pairingCharacter ψ B₁) f₁)
      (bicharacterFourier (selfDualMeasure (pairingCharacter ψ B₂)) (pairingCharacter ψ B₂) f₂)
      0, bicharacterFourier_bicharacterFourier_selfDualMeasure he₁ hf₁,
      bicharacterFourier_bicharacterFourier_selfDualMeasure he₂ hf₂]
    simp [f₁, f₂]

end SelfDual

/-! ### The statement -/

/-- Proof of `SelfDualPiStatement`: the self-dual measure of an orthogonal sum is the product of
the self-dual measures, and unit Haar measures are compatible with finite products. -/
theorem selfDualPi : SelfDualPiStatement.{u₁, u₂, u₃, u₄} := by
  intro F _ _ _ _
  refine ⟨fun ι _ C _ _ _ _ _ _ _ _ _ _ _ => ?_,
    fun C₁ C₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
  · have : ∀ i, IsTopologicalRing (C i) := fun i => IsModuleTopology.isTopologicalRing F (C i)
    have : ∀ i, IsFiniteDimensionalOverLocalField F (C i) := fun i =>
      ⟨inferInstance, inferInstance⟩
    refine ⟨fun ψ B hs hnd _ => pairingSelfDualMeasure_pi ψ B hs hnd, fun μ _ _ _ => ?_⟩
    exact map_unitHaarOfAdditive_pi
      (Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F))
      (fun i => Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F)) μ
  · have := IsModuleTopology.isTopologicalRing F C₁
    have := IsModuleTopology.isTopologicalRing F C₂
    have : IsFiniteDimensionalOverLocalField F C₁ := ⟨inferInstance, inferInstance⟩
    have : IsFiniteDimensionalOverLocalField F C₂ := ⟨inferInstance, inferInstance⟩
    refine ⟨fun ψ B₁ B₂ hs₁ hs₂ hnd₁ hnd₂ _ _ =>
      pairingSelfDualMeasure_prod ψ B₁ B₂ hs₁ hs₂ hnd₁ hnd₂, fun μ₁ μ₂ _ _ _ _ _ => ?_⟩
    exact map_unitHaarOfAdditive_prod
      (Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F))
      (Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F))
      (Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F)) μ₁ μ₂

end Langlands.HarmonicAnalysis.UnitConjugation
