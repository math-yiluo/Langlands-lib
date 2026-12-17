import Langlands.Covering.KazhdanPatterson.KPDiffuseWordExpansion
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-! # Continuous Satake parameters with a rotating eigenvalue -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

open MeasureTheory Filter
open scoped Classical

namespace Langlands.KazhdanPatterson

open Langlands.Unramified Langlands.Global Langlands.BaseChange KPSphericalCuspidalFamily CompletionPadic

section Roots

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {n : ℕ}

/-- A single eigenvalue varies by a nonconstant unitary character of the
real spectral space, almost everywhere where the density is nonzero. -/
def KPRotatingRoot (μ : Measure E) (d : E → ℂ) (u : E → Eigenvalues n) : Prop :=
  ∃ (b : ℂˣ) (L : E →ₗ[ℝ] ℝ), L ≠ 0 ∧
    ∀ᵐ x ∂μ, d x ≠ 0 → ∃ a ∈ u x, (a : ℂ) = (b : ℂ) * Complex.exp (L x * Complex.I)

/-- A positive-rank block twisted by the imaginary power of a residue
cardinality still supplies a rotating root after any positive power map. -/
theorem KPRotatingRoot.of_twist {μ : Measure E} {d : E → ℂ} {u : E → Eigenvalues n}
    {m k : ℕ} (p : Eigenvalues (m+1)) (hk : 0 < k) {q : ℝ} (hq : 1 < q)
    (L : E →ₗ[ℝ] ℝ) (hL : L ≠ 0)
    (hp : ∀ᵐ x ∂μ, d x ≠ 0 → ∀ b ∈ p, ∃ a ∈ u x,
      (a : ℂ) = ((b : ℂ) * (q : ℂ) ^ ((L x : ℂ) * Complex.I)) ^ k) :
    KPRotatingRoot μ d u := by
  obtain ⟨b,hb⟩ := Sym.exists_mem p
  have hq' : 0 < q := lt_trans zero_lt_one hq
  have hq₀ : (q : ℂ) ≠ 0 := by exact_mod_cast hq'.ne'
  have ht : (k : ℝ) * Real.log q ≠ 0 := (mul_pos (by exact_mod_cast hk) (Real.log_pos hq)).ne'
  refine ⟨b ^ k, ((k : ℝ) * Real.log q) • L, smul_ne_zero ht hL, ?_⟩
  filter_upwards [hp] with x hx hd
  obtain ⟨a,ha,he⟩ := hx hd b hb
  refine ⟨a,ha,?_⟩
  rw [he, mul_pow, Complex.cpow_def_of_ne_zero hq₀, ← Complex.exp_nat_mul,
    Units.val_pow_eq_pow_val, LinearMap.smul_apply, smul_eq_mul]
  push_cast
  rw [Complex.ofReal_log hq'.le]
  ring_nf


variable [BorelSpace E] [LocallyCompactSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private theorem ae_rotate_ne (L : E →ₗ[ℝ] ℝ) (hL : L ≠ 0) (a b : ℂˣ) :
    ∀ᵐ x ∂μ, (a : ℂ) ≠ (b : ℂ) * Complex.exp (L x * Complex.I) := by
  have hsur : Function.Surjective L := by
    obtain ⟨y,hy⟩ : ∃ y, L y ≠ 0 := by
      by_contra! hy
      exact hL (LinearMap.ext hy)
    intro t
    exact ⟨(t / L y) • y, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hy]⟩
  let z := Complex.log ((a : ℂ) / (b : ℂ))
  let S := Set.range fun k : ℤ => (z + (k : ℂ) * (2 * Real.pi * Complex.I)).im
  have hS : S.Countable := Set.countable_range _
  have ht : ∀ᵐ x ∂μ, L x ∈ Sᶜ :=
    (ae_comp_linearMap_mem_iff L μ volume hsur hS.measurableSet.compl).mpr
      (measure_eq_zero_iff_ae_notMem.mp (hS.measure_zero volume))
  filter_upwards [ht] with x hx he
  have hexp : Complex.exp (L x * Complex.I) = Complex.exp z := by
    rw [Complex.exp_log (div_ne_zero a.ne_zero b.ne_zero), he]
    field_simp
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  exact hx ⟨k, by simp [← hk]⟩

/-- No prescribed multiset can occur on a set of positive Haar measure
where the density is nonzero. -/
theorem KPRotatingRoot.ae_ne {d : E → ℂ} {u : E → Eigenvalues n}
    (h : KPRotatingRoot μ d u) (p : Eigenvalues n) : ∀ᵐ x ∂μ, d x ≠ 0 → u x ≠ p := by
  obtain ⟨b,L,hL,ha⟩ := h
  let T := (p : Multiset ℂˣ).toFinset
  have ht : ∀ᵐ x ∂μ, ∀ a : T, (a.val : ℂ) ≠ (b : ℂ) * Complex.exp (L x * Complex.I) :=
    ae_all_iff.mpr fun a => ae_rotate_ne L hL a.val b
  filter_upwards [ht, ha] with x hx hax hd he
  obtain ⟨a,ha,heq⟩ := hax hd
  rw [he] at ha
  exact hx ⟨a,Multiset.mem_toFinset.mpr (Sym.mem_coe.mpr ha)⟩ heq

end Roots

section Series

variable {J : Type} {E : J → Type} [m : ∀ i, MeasurableSpace (E i)]

private theorem measurableEmbedding_mk (i : J) :
    MeasurableEmbedding (Sigma.mk i : E i → Sigma E) := by
  have hinj : Function.Injective (Sigma.mk i : E i → Sigma E) := by
    intro x y h
    simpa using h
  refine ⟨hinj, fun s hs => ?_, fun s hs => ?_⟩
  · exact (MeasurableSpace.measurableSet_iInf.mp hs) i
  · apply MeasurableSpace.measurableSet_iInf.mpr
    intro j
    change MeasurableSet (Sigma.mk j ⁻¹' (Sigma.mk i '' s : Set (Sigma E)))
    by_cases hij : i = j
    · subst j
      rwa [Set.preimage_image_eq _ hinj]
    have he : (Sigma.mk j ⁻¹' (Sigma.mk i '' s : Set (Sigma E))) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨y,_,he⟩
      exact hij (congrArg Sigma.fst he)
    rw [he]
    exact MeasurableSet.empty

variable [Countable J]

private theorem integral_series (μ : ∀ i, Measure (E i)) (f : Sigma E → ℂ)
    (hf : ∀ i, Integrable (fun x => f ⟨i,x⟩) (μ i))
    (hs : Summable fun i => ∫ x, ‖f ⟨i,x⟩‖ ∂μ i) :
    let ν := Measure.sum (fun i => (μ i).map (Sigma.mk i : E i → Sigma E))
    Integrable f ν ∧ (∫ x, f x ∂ν) = ∑' i, ∫ x, f ⟨i,x⟩ ∂μ i := by
  intro ν
  have hi : Integrable f ν := by
    apply integrable_sum_measure
    · intro i
      exact (measurableEmbedding_mk i).integrable_map_iff.mpr (hf i)
    · simp_rw [fun i => (measurableEmbedding_mk (E := E) i).integral_map (fun x => ‖f x‖)]
      exact hs
  refine ⟨hi, (integral_sum_measure hi).trans ?_⟩
  exact tsum_congr fun i => (measurableEmbedding_mk i).integral_map f

variable {K : Type} [Field K] [NumberField K] {V : Finset (Global.FinitePlace K)} {r : ℕ}
  {w : {v // v ∉ V}} {F : List ({v // v ∉ V} × Fin (r+2) × Bool) → ℂ}

/-- Assemble countably many integrals in possibly different dimensions.
Only the bound at the chosen place must be uniform across summands. -/
theorem KPDiffuseWordExpansion.of_series (μ : ∀ i, Measure (E i)) (d : ∀ i, E i → ℂ)
    (u : ∀ i, E i → {v // v ∉ V} → Eigenvalues (r+1))
    (hb : ∀ j : Fin (r+2), ∃ M : ℝ, ∀ i, ∀ᵐ x ∂μ i,
      ‖standardHeckeScalar (padicField w.val) (u i x w) j‖ ≤ M)
    (ha : ∀ i a, ∀ᵐ x ∂μ i, d i x ≠ 0 → u i x w ≠ a)
    (hs : ∀ l, (∀ i, Integrable (fun x => d i x * (l.map (heckeLetters (u i x))).prod) (μ i)) ∧
      (Summable fun i => ∫ x, ‖d i x * (l.map (heckeLetters (u i x))).prod‖ ∂μ i) ∧
      (∑' i, ∫ x, d i x * (l.map (heckeLetters (u i x))).prod ∂μ i) = F l) :
    KPDiffuseWordExpansion V r w F := by
  let ν := Measure.sum (fun i => (μ i).map (Sigma.mk i : E i → Sigma E))
  refine ⟨Sigma E, inferInstance, ν, fun x => d x.1 x.2, fun x => u x.1 x.2, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨M,hM⟩ := hb j
    exact ⟨M, Measure.ae_sum_iff.mpr fun i => (measurableEmbedding_mk i).ae_map_iff.mpr (hM i)⟩
  · intro a
    exact Measure.ae_sum_iff.mpr fun i => (measurableEmbedding_mk i).ae_map_iff.mpr (ha i a)
  · intro l
    obtain ⟨hi,hl,he⟩ := hs l
    obtain ⟨hi',he'⟩ := integral_series μ
      (fun x => d x.1 x.2 * (l.map (heckeLetters (u x.1 x.2))).prod) hi hl
    exact ⟨hi',he'.trans he⟩

omit [Countable J] in
private theorem word_bound {W : Type} (μ : ∀ i, Measure (E i)) (t : ∀ i, E i → W → ℂ)
    (hb : ∀ v, ∃ M : ℝ, ∀ i, AEStronglyMeasurable (fun x => t i x v) (μ i) ∧
      ∀ᵐ x ∂μ i, ‖t i x v‖ ≤ M) (l : List W) :
    ∃ M : ℝ, ∀ i, AEStronglyMeasurable (fun x => (l.map (t i x)).prod) (μ i) ∧
      ∀ᵐ x ∂μ i, ‖(l.map (t i x)).prod‖ ≤ M := by
  induction l with
  | nil => exact ⟨1,fun i => ⟨aestronglyMeasurable_const, by simp⟩⟩
  | cons v l ih =>
    obtain ⟨A,hA⟩ := hb v
    obtain ⟨B,hB⟩ := ih
    refine ⟨A*B,fun i => ?_⟩
    simp only [List.map_cons, List.prod_cons]
    refine ⟨(hA i).1.mul (hB i).1, ?_⟩
    filter_upwards [(hA i).2, (hB i).2] with x hx hy
    rw [norm_mul]
    exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

/-- For Haar integrals with a rotating root at a common place, bounds and
measurability for individual standard scalars and absolute convergence for
the empty word imply the full diffuse expansion. -/
theorem KPDiffuseWordExpansion.of_rotating_series
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, BorelSpace (E i)] [∀ i, LocallyCompactSpace (E i)]
    (μ : ∀ i, Measure (E i)) [∀ i, (μ i).IsAddHaarMeasure] (d : ∀ i, E i → ℂ)
    (u : ∀ i, E i → {v // v ∉ V} → Eigenvalues (r+1))
    (hb : ∀ v : {v // v ∉ V}, ∀ j : Fin (r+2), ∃ M : ℝ, ∀ i,
      AEStronglyMeasurable (fun x => standardHeckeScalar (padicField v.val) (u i x v) j) (μ i) ∧
      ∀ᵐ x ∂μ i, ‖standardHeckeScalar (padicField v.val) (u i x v) j‖ ≤ M)
    (ha : ∀ i, KPRotatingRoot (μ i) (d i) (fun x => u i x w))
    (hd : ∀ i, Integrable (d i) (μ i)) (hs : Summable fun i => ∫ x, ‖d i x‖ ∂μ i)
    (he : ∀ l, (∑' i, ∫ x, d i x * (l.map (heckeLetters (u i x))).prod ∂μ i) = F l) :
    KPDiffuseWordExpansion V r w F := by
  let t := fun i x => heckeLetters (u i x)
  have ht : ∀ v, ∃ M : ℝ, ∀ i, AEStronglyMeasurable (fun x => t i x v) (μ i) ∧
      ∀ᵐ x ∂μ i, ‖t i x v‖ ≤ M := by
    rintro ⟨v,j,s⟩
    obtain ⟨M,hM⟩ := hb v j
    refine ⟨M,fun i => ?_⟩
    cases s
    · exact hM i
    · exact ⟨(hM i).1.star,by simpa [t, heckeLetters] using (hM i).2⟩
  refine of_series μ d u ?_ (fun i => (ha i).ae_ne) ?_
  · intro j
    obtain ⟨M,hM⟩ := hb w j
    exact ⟨M,fun i => (hM i).2⟩
  · intro l
    obtain ⟨M,hM⟩ := word_bound μ t ht l
    have hi (i : J) := (hd i).mul_bdd (hM i).1 (hM i).2
    refine ⟨hi, ?_, he l⟩
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun x => norm_nonneg _) ?_
      (hs.mul_right M)
    intro i
    rw [← integral_mul_const]
    refine integral_mono_ae (hi i).norm ((hd i).norm.mul_const M) ?_
    filter_upwards [(hM i).2] with x hx
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

end Series

end Langlands.KazhdanPatterson
