import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-! # Separation by products of Hilbert-space tests -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace

set_option autoImplicit false

namespace Langlands

private theorem l2_norm_sq_integral {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} (v : Lp ℂ 2 ν) :
    ‖v‖ ^ 2 = ∫ y, ‖v y‖ ^ 2 ∂ν := by
  have hv := L2.integrable_inner (𝕜 := ℂ) v v
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re hv]
  exact integral_congr_ae (.of_forall fun y => (norm_sq_eq_re_inner (𝕜 := ℂ) (v y)).symm)

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]

private theorem memLp_separatedProduct (v : ∀ i, Lp ℂ 2 (μ i)) :
    MemLp (fun x : ∀ i, X i => ∏ i, v i (x i)) 2 (Measure.pi μ) := by
  have hm := Finset.aestronglyMeasurable_fun_prod Finset.univ
    (fun i _ => (Lp.aestronglyMeasurable (v i)).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval μ i))
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  simp_rw [norm_prod, ← Finset.prod_pow]
  exact Integrable.fintype_prod_dep fun i =>
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v i))).mp (Lp.memLp (v i))

private def separatedProductLp (v : ∀ i, Lp ℂ 2 (μ i)) : Lp ℂ 2 (Measure.pi μ) :=
  (memLp_separatedProduct μ v).toLp (fun x => ∏ i, v i (x i))

private theorem coeFn_separatedProductLp (v : ∀ i, Lp ℂ 2 (μ i)) :
    separatedProductLp μ v =ᵐ[Measure.pi μ] (fun x => ∏ i, v i (x i)) :=
  (memLp_separatedProduct μ v).coeFn_toLp

private theorem norm_separatedProductLp (v : ∀ i, Lp ℂ 2 (μ i)) :
    ‖separatedProductLp μ v‖ = ∏ i, ‖v i‖ := by
  have hsq : ‖separatedProductLp μ v‖ ^ 2 = (∏ i, ‖v i‖) ^ 2 := by
    rw [l2_norm_sq_integral, ← Finset.prod_pow]
    calc
      _ = ∫ x : ∀ i, X i, ∏ i, ‖v i (x i)‖ ^ 2 ∂Measure.pi μ := by
        apply integral_congr_ae
        filter_upwards [coeFn_separatedProductLp μ v] with x hx
        rw [hx, norm_prod, ← Finset.prod_pow]
      _ = _ := by
        rw [integral_fintype_prod_eq_prod (μ := μ) (fun i (t : X i) => ‖v i t‖ ^ 2)]
        simp_rw [l2_norm_sq_integral]
  exact (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun i _ => norm_nonneg (v i))).mp hsq

omit [∀ i, SigmaFinite (μ i)] in
private theorem product_update [DecidableEq ι] (v : ∀ i, Lp ℂ 2 (μ i)) (i : ι)
    (a : Lp ℂ 2 (μ i)) (x : ∀ i, X i) :
    (∏ j, (update v i a j) (x j)) = a (x i) * ∏ j ∈ Finset.univ.erase i, v j (x j) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (update v i a j) (x j)) (Finset.mem_univ i),
    update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.mem_erase.mp hj).1]

/-- Form the product of the coordinate functions as an element of the `L²`
space of the product measure. -/
def l2SeparatedProduct :
    ContinuousMultilinearMap ℂ (fun i => Lp ℂ 2 (μ i)) (Lp ℂ 2 (Measure.pi μ)) := by
  classical
  let T : MultilinearMap ℂ (fun i => Lp ℂ 2 (μ i)) (Lp ℂ 2 (Measure.pi μ)) :=
    { toFun := separatedProductLp μ
      map_update_add' := fun {_} v i a b => by
        apply Lp.ext
        filter_upwards [coeFn_separatedProductLp μ (update v i (a + b)),
          coeFn_separatedProductLp μ (update v i a), coeFn_separatedProductLp μ (update v i b),
          Lp.coeFn_add (separatedProductLp μ (update v i a)) (separatedProductLp μ (update v i b)),
          (Measure.quasiMeasurePreserving_eval μ i).ae_eq_comp (Lp.coeFn_add a b)]
          with x hab ha hb hadd hi
        rw [hab, hadd]
        simp only [Pi.add_apply, ha, hb]
        change (a + b) (x i) = a (x i) + b (x i) at hi
        rw [product_update μ, product_update μ, product_update μ, hi, add_mul]
      map_update_smul' := fun {_} v i c a => by
        apply Lp.ext
        filter_upwards [coeFn_separatedProductLp μ (update v i (c • a)),
          coeFn_separatedProductLp μ (update v i a), Lp.coeFn_smul c (separatedProductLp μ (update v i a)),
          (Measure.quasiMeasurePreserving_eval μ i).ae_eq_comp (Lp.coeFn_smul c a)]
          with x hca ha hsmul hi
        rw [hca, hsmul]
        simp only [Pi.smul_apply, smul_eq_mul, ha]
        change (c • a) (x i) = c • a (x i) at hi
        rw [product_update μ, product_update μ, hi, smul_eq_mul, mul_assoc] }
  exact T.mkContinuous 1 (fun v => (norm_separatedProductLp μ v).trans_le (one_mul _).symm.le)

theorem coeFn_l2SeparatedProduct (v : ∀ i, Lp ℂ 2 (μ i)) :
    l2SeparatedProduct μ v =ᵐ[Measure.pi μ] (fun x => ∏ i, v i (x i)) :=
  coeFn_separatedProductLp μ v

private theorem inner_l2SeparatedProduct (f : Lp ℂ 2 (Measure.pi μ))
    (v : ∀ i, Lp ℂ 2 (μ i)) :
    ⟪f, l2SeparatedProduct μ v⟫_ℂ =
      ∫ x, ⟪f x, ∏ i, v i (x i)⟫_ℂ ∂Measure.pi μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_l2SeparatedProduct μ v] with x hx
  rw [hx]

private theorem inner_l2SeparatedProduct_eq_zero_on_closedSpans
    (f : Lp ℂ 2 (Measure.pi μ)) (S : ∀ i, Set (Lp ℂ 2 (μ i)))
    (h : ∀ v, (∀ i, v i ∈ S i) → ⟪f, l2SeparatedProduct μ v⟫_ℂ = 0)
    (v : ∀ i, Lp ℂ 2 (μ i)) (hv : ∀ i, v i ∈ (Submodule.span ℂ (S i)).topologicalClosure) :
    ⟪f, l2SeparatedProduct μ v⟫_ℂ = 0 := by
  classical
  let L := (innerSL ℂ f).compContinuousMultilinearMap (l2SeparatedProduct μ)
  have onSpans (t : Finset ι) (w : ∀ i, Lp ℂ 2 (μ i))
      (hw : ∀ i, if i ∈ t then w i ∈ Submodule.span ℂ (S i) else w i ∈ S i) : L w = 0 := by
    induction t using Finset.induction_on generalizing w with
    | empty => exact h w (by simpa using hw)
    | @insert i t hi ih =>
      let Li := L.toMultilinearMap.toLinearMap w i
      have hle : Submodule.span ℂ (S i) ≤ LinearMap.ker Li := by
        apply Submodule.span_le.mpr
        intro a ha
        apply LinearMap.mem_ker.mpr
        change L (update w i a) = 0
        apply ih
        intro j
        by_cases hji : j = i
        · subst j
          simpa [hi] using ha
        · simpa [Finset.mem_insert, hji, update_of_ne hji] using hw j
      have hwi : w i ∈ Submodule.span ℂ (S i) := by simpa using hw i
      have hz := LinearMap.mem_ker.mp (hle hwi)
      change L (update w i (w i)) = 0 at hz
      rwa [update_eq_self] at hz
  have hsub : (univ.pi fun i => (Submodule.span ℂ (S i) : Set _)) ⊆ L ⁻¹' {0} := by
    intro w hw
    exact onSpans Finset.univ w (fun i => by simpa using hw i (mem_univ i))
  have hclosure := closure_minimal hsub (isClosed_singleton.preimage L.cont)
  rw [closure_pi_set] at hclosure
  exact hclosure (fun i _ => hv i)

private theorem inner_l2SeparatedProduct_update_projection {n : ℕ}
    {Y : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (Y i)]
    (ν : ∀ i, Measure (Y i)) [∀ i, SigmaFinite (ν i)]
    (f : Lp ℂ 2 (Measure.pi ν)) (v : ∀ i, Lp ℂ 2 (ν i)) (i : Fin (n + 1))
    (K : Submodule ℂ (Lp ℂ 2 (ν i))) [K.HasOrthogonalProjection]
    (hSlice : ∀ᵐ y ∂Measure.pi (fun j => ν (i.succAbove j)),
      ∃ w : K, (fun t => f (i.insertNth t y)) =ᵐ[ν i] ⇑(w : Lp ℂ 2 (ν i))) :
    ⟪f, l2SeparatedProduct ν (update v i (K.starProjection (v i)))⟫_ℂ =
      ⟪f, l2SeparatedProduct ν v⟫_ℂ := by
  let ρ := Measure.pi (fun j => ν (i.succAbove j))
  let e := (MeasurableEquiv.piFinSuccAbove Y i).symm
  have he : MeasurePreserving e ((ν i).prod ρ) (Measure.pi ν) :=
    (measurePreserving_piFinSuccAbove ν i).symm
  have pairIntegral (a : ∀ j, Lp ℂ 2 (ν j)) :
      ⟪f, l2SeparatedProduct ν a⟫_ℂ =
        ∫ y, ∫ t, (∏ j : Fin n, a (i.succAbove j) (y j)) *
          ⟪f (i.insertNth t y), a i t⟫_ℂ ∂ν i ∂ρ := by
    have ha : Integrable (fun x => ⟪f x, ∏ j, a j (x j)⟫_ℂ) (Measure.pi ν) :=
      (L2.integrable_inner f (l2SeparatedProduct ν a)).congr (by
        filter_upwards [coeFn_l2SeparatedProduct ν a] with x hx
        rw [hx])
    rw [inner_l2SeparatedProduct, ← he.integral_comp']
    change (∫ z, ((fun x => ⟪f x, ∏ j, a j (x j)⟫_ℂ) ∘ e) z ∂(ν i).prod ρ) = _
    rw [integral_prod_symm _ (he.integrable_comp_of_integrable ha)]
    congr 1
    funext y
    congr 1
    funext t
    change ⟪f (i.insertNth t y), ∏ j, a j (i.insertNth t y j)⟫_ℂ = _
    rw [i.prod_univ_succAbove]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, RCLike.inner_apply]
    ring
  rw [pairIntegral, pairIntegral]
  apply integral_congr_ae
  filter_upwards [hSlice] with y hy
  obtain ⟨w, hw⟩ := hy
  have sliceInner (a : Lp ℂ 2 (ν i)) :
      (∫ t, ⟪f (i.insertNth t y), a t⟫_ℂ ∂ν i) = ⟪(w : Lp ℂ 2 (ν i)), a⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw] with t ht
    rw [ht]
  simp only [update_of_ne (Fin.succAbove_ne _ _), update_self, integral_const_mul, sliceInner]
  congr 1
  exact (K.coe_inner w (K.orthogonalProjectionOnto (v i))).trans
    (K.inner_orthogonalProjectionOnto_eq_of_mem_left w (v i))

private theorem eq_zero_of_inner_l2SeparatedProduct_eq_zero
    (f : Lp ℂ 2 (Measure.pi μ)) (h : ∀ v, ⟪f, l2SeparatedProduct μ v⟫_ℂ = 0) : f = 0 := by
  classical
  have boxIntegral (A : ∀ i, Set (X i)) (hA : ∀ i, MeasurableSet (A i))
      (hvol : ∀ i, μ i (A i) ≠ ∞) : (∫ x in univ.pi A, f x ∂Measure.pi μ) = 0 := by
    let v (i : ι) := indicatorConstLp 2 (hA i) (hvol i) (1 : ℂ)
    have hv : ∀ᵐ x : (∀ i, X i) ∂Measure.pi μ,
        ∀ i, v i (x i) = (A i).indicator (fun _ => (1 : ℂ)) (x i) :=
      ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval μ i).ae_eq_comp
        indicatorConstLp_coeFn
    have hz : ⟪l2SeparatedProduct μ v, f⟫_ℂ = 0 := inner_eq_zero_symm.mp (h v)
    rw [← hz, L2.inner_def, ← integral_indicator (MeasurableSet.univ_pi hA)]
    apply integral_congr_ae
    filter_upwards [hv, coeFn_l2SeparatedProduct μ v] with x hx hprod
    by_cases hmem : x ∈ univ.pi A
    · have hp : (∏ i, v i (x i)) = 1 := Finset.prod_eq_one fun i _ => by
        rw [hx i, indicator_of_mem (hmem i (mem_univ i))]
      rw [indicator_of_mem hmem, hprod.trans hp, RCLike.inner_apply]
      simp
    · obtain ⟨i, hi⟩ : ∃ i, x i ∉ A i := by simpa [mem_univ_pi, not_forall] using hmem
      have hp : (∏ i, v i (x i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hx i, indicator_of_notMem hi])
      rw [indicator_of_notMem hmem, hprod.trans hp, inner_zero_left]
  let R (k : ℕ) := univ.pi (fun i => spanningSets (μ i) k)
  have hR (k : ℕ) : MeasurableSet (R k) :=
    MeasurableSet.univ_pi (fun i => measurableSet_spanningSets (μ i) k)
  have hlocal (k : ℕ) : ∀ᵐ x ∂(Measure.pi μ).restrict (R k), f x = 0 := by
    let ν := (Measure.pi μ).restrict (R k)
    let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by
      dsimp only [R]
      rw [Measure.pi_pi]
      exact ENNReal.prod_ne_top fun i _ => (measure_spanningSets_lt_top (μ i) k).ne)
    have hInt : Integrable f ν :=
      ((Lp.memLp f).mono_measure Measure.restrict_le_self).integrable (by norm_num)
    let C := (Set.pi univ : (∀ i, Set (X i)) → Set (∀ i, X i)) ''
      (Set.pi univ fun i => {A : Set (X i) | MeasurableSet A})
    have hC : ∀ s ∈ C, ν.withDensityᵥ (⇑f) s = (0 : VectorMeasure (∀ i, X i) ℂ) s := by
      rintro _ ⟨A, hA, rfl⟩
      have hAm (i : ι) : MeasurableSet (A i) := hA i (mem_univ i)
      have hm := MeasurableSet.univ_pi hAm
      rw [withDensityᵥ_apply hInt hm, zero_apply]
      change (∫ x, f x ∂((Measure.pi μ).restrict (R k)).restrict (univ.pi A)) = 0
      rw [Measure.restrict_restrict hm]
      dsimp only [R]
      rw [← pi_inter_distrib]
      exact boxIntegral _ (fun i => (hAm i).inter (measurableSet_spanningSets (μ i) k))
        (fun i => ((measure_mono inter_subset_right).trans_lt
          (measure_spanningSets_lt_top (μ i) k)).ne)
    have htotal : univ ∈ C := by
      exact ⟨fun _ => univ, fun _ _ => MeasurableSet.univ, pi_univ univ⟩
    have hz := VectorMeasure.ext_of_generateFrom C hC generateFrom_pi.symm isPiSystem_pi
      (hC univ htotal)
    rw [← withDensityᵥ_zero] at hz
    exact hInt.ae_eq_of_withDensityᵥ_eq (integrable_zero _ _ _) hz
  have hglobal : ∀ k, ∀ᵐ x ∂Measure.pi μ, x ∈ R k → f x = 0 :=
    fun k => (ae_restrict_iff' (hR k)).mp (hlocal k)
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hglobal, Lp.coeFn_zero ℂ 2 (Measure.pi μ)] with x hx hz
  let k := Finset.univ.sup (fun i => spanningSetsIndex (μ i) (x i))
  have hk : x ∈ R k := fun i _ =>
    mem_spanningSets_of_index_le (μ i) (x i)
      (Finset.le_sup (f := fun j => spanningSetsIndex (μ j) (x j)) (Finset.mem_univ i))
  exact (hx k hk).trans (hz.symm)

/-- Coordinate slices in the closed spans of the tests are detected by the products of tests. -/
def FiniteProductL2SliceSeparationStatement : Prop :=
  ∀ {n : ℕ} {Y : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (Y i)]
    (ν : ∀ i, Measure (Y i)) [∀ i, SigmaFinite (ν i)]
    (S : ∀ i, Set (Lp ℂ 2 (ν i))) (f : Lp ℂ 2 (Measure.pi ν)),
    (∀ i, ∀ᵐ y ∂Measure.pi (fun j => ν (i.succAbove j)),
      ∃ w : (Submodule.span ℂ (S i)).topologicalClosure,
        (fun t => f (i.insertNth t y)) =ᵐ[ν i] ⇑(w : Lp ℂ 2 (ν i))) →
    (∀ v, (∀ i, v i ∈ S i) → ⟪f, l2SeparatedProduct ν v⟫_ℂ = 0) → f = 0

theorem finiteProductL2SliceSeparation : FiniteProductL2SliceSeparationStatement := by
  classical
  intro n Y _ ν _ S f hSlice h
  let K (i : Fin (n + 1)) := (Submodule.span ℂ (S i)).topologicalClosure
  let (i : Fin (n + 1)) : CompleteSpace (K i) :=
    (Submodule.span ℂ (S i)).isClosed_topologicalClosure.completeSpace_coe
  apply eq_zero_of_inner_l2SeparatedProduct_eq_zero ν f
  intro v
  have project (t : Finset (Fin (n + 1))) :
      ⟪f, l2SeparatedProduct ν (fun i => if i ∈ t then (K i).starProjection (v i)
        else v i)⟫_ℂ = ⟪f, l2SeparatedProduct ν v⟫_ℂ := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      let a := fun j => if j ∈ t then (K j).starProjection (v j) else v j
      have hupdate :
          (fun j => if j ∈ insert i t then (K j).starProjection (v j) else v j) =
            update a i ((K i).starProjection (v i)) := by
        funext j
        by_cases hji : j = i
        · subst j
          simp
        · simp [Finset.mem_insert, hji, a]
      rw [hupdate]
      refine (Eq.trans ?_ ih)
      simpa only [a, ite_eq_right hi] using
        inner_l2SeparatedProduct_update_projection ν f a i (K i) (hSlice i)
  rw [← project Finset.univ]
  apply inner_l2SeparatedProduct_eq_zero_on_closedSpans ν f S h
  intro i
  simpa only [Finset.mem_univ, ite_true, Submodule.starProjection_apply] using
    ((K i).orthogonalProjectionOnto (v i)).property

end Langlands
