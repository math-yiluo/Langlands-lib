import Langlands.Stabilization.Global.HeckeTensor

/-! # Proof of the trace products on the fixed space of the outside group -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology Langlands.Analysis.OperatorIdeals
open scoped Classical

namespace Langlands.Stabilization.Global

universe z t

namespace HeckeTensor

/-- Let `d v` be complex families with sums `T v`, for `v` in a finite type.
If the product family `i ↦ ∏ v, d v (i v)` over tuples is summable, its sum is
`∏ v, T v`: the partial sums over the boxes `∏ v, s v` are the products of the
partial sums over the sets `s v`. -/
theorem tsum_pi_prod {S : Type} [Fintype S] {I : S → Type*} (d : ∀ v, I v → ℂ)
    (T : S → ℂ) (hd : ∀ v, HasSum (d v) (T v))
    (hF : Summable (fun i : (∀ v, I v) => ∏ v, d v (i v))) :
    ∑' i : (∀ v, I v), ∏ v, d v (i v) = ∏ v, T v := by
  have hbox : Tendsto (fun s : (∀ v, Finset (I v)) => Fintype.piFinset s) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun A => ⟨fun v => A.image (fun x => x v), ?_⟩
    intro s hs x hx
    rw [Fintype.mem_piFinset]
    exact fun v => hs v (Finset.mem_image_of_mem _ hx)
  have h1 : Tendsto (fun s : (∀ v, Finset (I v)) => ∏ v, ∑ k ∈ s v, d v k) atTop
      (𝓝 (∑' i : (∀ v, I v), ∏ v, d v (i v))) := by
    have := hF.hasSum.comp hbox
    simpa only [Function.comp_def, Finset.prod_univ_sum] using this
  have h2 : Tendsto (fun s : (∀ v, Finset (I v)) => ∏ v, ∑ k ∈ s v, d v k) atTop
      (𝓝 (∏ v, T v)) := by
    refine tendsto_finsetProd _ fun v _ => ?_
    have hv : Tendsto (fun s : (∀ v, Finset (I v)) => s v) atTop atTop :=
      Monotone.tendsto_atTop_atTop (fun _ _ h => h v)
        fun A => ⟨Function.update ⊥ v A, by simp⟩
    exact (hd v).comp hv
  exact tendsto_nhds_unique h1 h2

end HeckeTensor

namespace TestAction

variable {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H}
  {Q : Submodule ℂ (H → ℂ)} (R : TestAction.{z} M Q)

/-- A diagonal coefficient of an integrated operator is the integral of the
test against the matrix coefficient. -/
theorem inner_act_eq_integral (f : Q) (a c : R.V) :
    Inner.inner ℂ a (R.act f c) = by
      let _ := M.measurable
      exact ∫ x, f.val x * Inner.inner ℂ a (R.π x c) ∂M.vol := by
  let _ := M.measurable
  rw [R.integrated f c]
  rw [← integral_inner (R.integrable f c) a]
  simp_rw [inner_smul_right]

/-- Left invariance of the test under `U` puts the image of the integrated
operator in the fixed space of `U`. -/
theorem fixed_act_of_invariant [IsTopologicalGroup H] (U : Set H) (f : Q)
    (hf : Invariant U f) (x : R.V) : R.Fixed U (R.act f x) := by
  let _ := M.measurable
  have := M.borel
  have := M.haar
  intro g hg
  rw [R.integrated f x]
  rw [← ContinuousLinearMap.integral_comp_comm (R.π g) (R.integrable f x)]
  have key : ∀ y, R.π g (f.val y • R.π y x) =
      (fun w => f.val (g⁻¹ * w) • R.π w x) (g * y) := by
    intro y
    simp only [map_smul, inv_mul_cancel_left, map_mul, mul_apply_eq_comp]
  simp_rw [key]
  rw [integral_mul_left_eq_self (fun w => f.val (g⁻¹ * w) • R.π w x) g]
  congr 1
  funext w
  congr 1
  have h := hf g hg (g⁻¹ * w)
  rw [mul_inv_cancel_left] at h
  exact h.symm

variable {S : Type} [Fintype S] {G : S → Type} [∀ v, Group (G v)]
  [∀ v, TopologicalSpace (G v)] {N : ∀ v, HaarData (G v)}
  {D : ∀ v, Submodule ℂ (G v → ℂ)} {P : ∀ v, TestAction.{t} (N v) (D v)}

namespace ProductBasis

variable {R} {U : Set H} {u : H → ℂ} {p : H → ∀ v, G v}

/-- The integrated diagonal on the fixed part of a product basis is `b c` times
the product of the local integrated diagonals. -/
theorem inner_act_inl (C : R.ProductBasis P U u p) (f : Q) (b : ℂ) (g : ∀ v, D v)
    (hfg : ∀ x, f.val x = b * (∏ v, (g v).val (p x v)) * u x) (i : ∀ v, C.I v) :
    Inner.inner ℂ (C.basis (.inl i)) (R.act f (C.basis (.inl i))) =
      b * (C.c : ℂ) * ∏ v, Inner.inner ℂ (C.B v (i v)) ((P v).act (g v) (C.B v (i v))) := by
  let _ := M.measurable
  let _ : ∀ v, MeasurableSpace (G v) := fun v => (N v).measurable
  have := C.sigma
  let φ : ∀ v, G v → ℂ := fun v w =>
    (g v).val w * Inner.inner ℂ (C.B v (i v)) ((P v).π w (C.B v (i v)))
  have hφ : ∀ v, Integrable (φ v) (N v).vol := by
    intro v
    have := Integrable.const_inner (𝕜 := ℂ) (C.B v (i v)) ((P v).integrable (g v) (C.B v (i v)))
    simpa only [inner_smul_right] using this
  have hloc : ∀ v, ∫ w, φ v w ∂(N v).vol =
      Inner.inner ℂ (C.B v (i v)) ((P v).act (g v) (C.B v (i v))) :=
    fun v => ((P v).inner_act_eq_integral (g v) _ _).symm
  let Φ : (∀ v, G v) → ℂ := fun y => ∏ v, φ v (y v)
  have hΦ : Integrable Φ (Measure.pi fun v => (N v).vol) := Integrable.fintype_prod_dep hφ
  have hpoint : ∀ x, f.val x * Inner.inner ℂ (C.basis (.inl i)) (R.π x (C.basis (.inl i))) =
      (Function.support u).indicator (fun x => b * Φ (p x)) x := by
    intro x
    by_cases hx : x ∈ Function.support u
    · rw [Set.indicator_of_mem hx, hfg, mul_assoc (b * _), C.tensor x hx i i, mul_assoc,
        ← Finset.prod_mul_distrib]
    · rw [Set.indicator_of_notMem hx, hfg, Function.notMem_support.mp hx]
      ring
  have hmap : ∫ x, Φ (p x) ∂(M.vol.restrict (Function.support u)) =
      ∫ y, Φ y ∂(ENNReal.ofReal C.c • Measure.pi fun v => (N v).vol) := by
    rw [← C.measure.map_eq]
    refine (integral_map C.measure.measurable.aemeasurable ?_).symm
    rw [C.measure.map_eq]
    exact hΦ.aestronglyMeasurable.smul_measure _
  rw [R.inner_act_eq_integral]
  simp_rw [hpoint]
  rw [integral_indicator C.support, integral_const_mul, hmap, integral_smul_measure,
    integral_fintype_prod_eq_prod, ENNReal.toReal_ofReal C.positive.le]
  simp_rw [hloc]
  rw [Complex.real_smul]
  ring

/-- The diagonal entries on the complement of the fixed space vanish. -/
theorem inner_act_inr [IsTopologicalGroup H] (C : R.ProductBasis P U u p) (f : Q)
    (hf : Invariant U f) (j : C.extra) :
    Inner.inner ℂ (C.basis (.inr j)) (R.act f (C.basis (.inr j))) = 0 :=
  C.complement _ (R.fixed_act_of_invariant U f hf _) j

/-- The trace of the integrated operator is `b c` times the product of the
local traces. -/
theorem operatorTrace_act [IsTopologicalGroup H]
    (hB : OperatorTraceBasisStatement.{z, max t z})
    (hB' : OperatorTraceBasisStatement.{t, t})
    (C : R.ProductBasis P U u p) (f : Q) (hf : Invariant U f) (b : ℂ) (g : ∀ v, D v)
    (hfg : ∀ x, f.val x = b * (∏ v, (g v).val (p x v)) * u x) :
    operatorTrace (R.act f) = b * (C.c : ℂ) * ∏ v, operatorTrace ((P v).act (g v)) := by
  obtain ⟨hsum, htr⟩ := hB R.V (R.act f) _ C.basis (R.traceClass f)
  rw [htr, traceIn]
  have hsupp : Function.support (fun k => Inner.inner ℂ (C.basis k) (R.act f (C.basis k))) ⊆
      Set.range Sum.inl := by
    intro k hk
    rcases k with i | j
    · exact ⟨i, rfl⟩
    · exact absurd (C.inner_act_inr f hf j) hk
  rw [← Sum.inl_injective.tsum_eq hsupp]
  have hdiag := C.inner_act_inl f b g hfg
  simp only [hdiag]
  rw [tsum_mul_left]
  rcases eq_or_ne b 0 with rfl | hb
  · rw [zero_mul, zero_mul, zero_mul]
  have hc : (b * (C.c : ℂ)) ≠ 0 :=
    mul_ne_zero hb (Complex.ofReal_ne_zero.mpr C.positive.ne')
  refine congrArg (fun y => b * (C.c : ℂ) * y) ?_
  have hS : Summable (fun i : (∀ v, C.I v) =>
      Inner.inner ℂ (C.basis (.inl i)) (R.act f (C.basis (.inl i)))) :=
    (hsum.comp_injective Sum.inl_injective).of_norm
  have hF : Summable (fun i : (∀ v, C.I v) =>
      ∏ v, Inner.inner ℂ (C.B v (i v)) ((P v).act (g v) (C.B v (i v)))) := by
    refine (hS.mul_left (b * (C.c : ℂ))⁻¹).congr fun i => ?_
    rw [hdiag, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hloc : ∀ v, HasSum (fun k => Inner.inner ℂ (C.B v k) ((P v).act (g v) (C.B v k)))
      (operatorTrace ((P v).act (g v))) := by
    intro v
    obtain ⟨hsv, htv⟩ :=
      hB' (P v).V ((P v).act (g v)) (C.I v) (C.B v) ((P v).traceClass (g v))
    have h := hsv.of_norm.hasSum
    rw [htv]
    exact h
  exact HeckeTensor.tsum_pi_prod
    (fun v k => Inner.inner ℂ (C.B v k) ((P v).act (g v) (C.B v k)))
    (fun v => operatorTrace ((P v).act (g v))) hloc hF

end ProductBasis

end TestAction

/-- Proof of `HeckeTensorStatement`. -/
theorem heckeTensor : HeckeTensorStatement.{z, t} := by
  intro hB hB' hL H _ _ _ M Q R U f hf
  have hfix := R.fixed_act_of_invariant U f hf
  refine ⟨hfix, fun h0 => ?_, ?_⟩
  · have h : R.act f = 0 := by
      ext x
      exact h0 _ (hfix x)
    exact ⟨h, by rw [h]; exact (hL R.V).1⟩
  · intro S _ G _ _ N D P u p C b g hfg
    exact ⟨C.inner_act_inl f b g hfg, C.inner_act_inr f hf,
      C.operatorTrace_act hB hB' f hf b g hfg⟩

end Langlands.Stabilization.Global
