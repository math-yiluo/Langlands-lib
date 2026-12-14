import Langlands.Global.SplitRapidDecay

/-! # Uniform decay from Wigner estimates in two variables -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open MeasureTheory MeasureTheory.Measure Set
open scoped ComplexConjugate

namespace Langlands.Global.WeilSiegel

variable {E H ι : Type*} [NormedAddCommGroup E] [AddCommGroup H] [TopologicalSpace H]

/-- Common finite support and uniform real decay for a family of tests. -/
def HasTestDecay (f : ι → (E × H) → ℂ) : Prop :=
  HasSplitDecay (fun t : ι × (E × H) => t.2.1) (fun t => t.2.2) (fun t => f t.1 t.2)

variable [MeasurableSpace E] [MeasurableSpace H]

/-- Joint uniform real decay and compact finite support of the Wigner transforms. -/
def HasWignerDecay (μ : Measure (E × H)) (b : (E × H) → (E × H) → Circle) (f : ι → (E × H) → ℂ) : Prop :=
  HasSplitDecay (fun t : ι × (E × H) × (E × H) => (t.2.1.1,t.2.2.1)) (fun t => (t.2.1.2,t.2.2.2))
    (fun t => phaseWigner μ b (f t.1) t.2.1 t.2.2)

variable {μ : Measure (E × H)} {b : (E × H) → (E × H) → Circle} {f : ι → (E × H) → ℂ}

/-- Common Wigner decay after transformation by maps admitting uniform
inverse bounds on the real and finite coordinates. -/
theorem HasWignerDecay.transport {κ : Type*} (h : HasWignerDecay μ b f)
    (i : κ → ι) (g : κ → (E × H) → ℂ) (U V : κ → (E × H) → (E × H) → (E × H))
    (he : ∀ j x y, ‖phaseWigner μ b (g j) x y‖ ≤
      ‖phaseWigner μ b (f (i j)) (U j x y) (V j x y)‖)
    (hs : ∀ K : Set (H × H), IsCompact K → ∃ K' : Set (H × H), IsCompact K' ∧
      ∀ j x y, ((U j x y).2, (V j x y).2) ∈ K → (x.2, y.2) ∈ K')
    (C : ℝ) (hC : 1 ≤ C)
    (hp : ∀ j (x y : E × H), ‖(x.1, y.1)‖ ≤ C * ‖((U j x y).1, (V j x y).1)‖) :
    HasWignerDecay μ b g := by
  unfold HasWignerDecay at *
  refine h.pullback (fun t : κ × (E × H) × (E × H) => (i t.1,U t.1 t.2.1 t.2.2,V t.1 t.2.1 t.2.2)) _ _ _
    ?_ (fun t => he t.1 t.2.1 t.2.2) C hC (fun t => hp t.1 t.2.1 t.2.2)
  intro K hK
  obtain ⟨K', hK', hk⟩ := hs K hK
  exact ⟨K', hK', fun t => hk t.1 t.2.1 t.2.2⟩

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsTopologicalAddGroup H]
    [MeasurableAdd₂ (E × H)] [MeasurableNeg (E × H)]
    [SFinite μ] [μ.IsAddRightInvariant]
    (hμ : HasSplitMajorants μ) (r : H → H) (hr : Continuous r) (hr' : ∀ x, r (x + x) = x)
    (hb : ∀ x y z, b x (y + z) = b x y * b x z)
    (hb' : ∀ x y z, b (x + y) z = b x z * b y z)
    (hm : Measurable fun p : (E × H) × (E × H) => (b p.1 p.2 : ℂ))
    (hfm : ∀ i, Measurable (f i)) (hf : ∀ i, Integrable (f i) μ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] in
private theorem norm_le_double (x : E) : ‖x‖ ≤ ‖x + x‖ := by
  rw [← two_smul ℝ x, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith [norm_nonneg x]

include hμ hr hr' hb hb' hm hfm hf

/-- Wigner decay controls the transformed tests before inversion is known. -/
theorem HasWignerDecay.transform (h : HasWignerDecay μ b f) :
    HasTestDecay (fun i => phaseFourier μ b (f i)) := by
  have hm' (y) : Measurable fun x => (b x y : ℂ) := hm.comp (measurable_id.prodMk measurable_const)
  unfold HasTestDecay
  refine HasSplitDecay.of_marginal hμ
    (fun (t : ι × (E × H)) z => phaseWigner μ b (f t.1) z (-(t.2 + t.2))) ?_ (fun t =>
      norm_phaseFourier_sq_le_integral_phaseWigner μ b _ hb hb' hm' (hfm t.1) (hf t.1) t.2)
  unfold HasWignerDecay at h
  refine h.pullback (fun t : (ι × (E × H)) × (E × H) => (t.1.1,t.2,-(t.1.2 + t.1.2))) _ _ _ ?_ (fun _ => le_rfl) 1 le_rfl ?_
  · intro K hK
    let R := fun t : H × H => (r (-t.2), t.1)
    refine ⟨R '' K, hK.image (by unfold R; fun_prop), fun t ht => ⟨_,ht,?_⟩⟩
    simp [R,hr']
  · intro t
    simp only [Prod.norm_def, Prod.fst_neg, Prod.fst_add, norm_neg, one_mul]
    rw [max_comm]
    exact max_le_max le_rfl (norm_le_double _)

omit [IsTopologicalAddGroup H] in
/-- With inversion, the same joint Wigner estimate also controls the tests. -/
theorem HasWignerDecay.original [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    (hs : ∀ x y, b x y = b y x) (hFm : ∀ i, Measurable (phaseFourier μ b (f i)))
    (hF : ∀ i, Integrable (phaseFourier μ b (f i)) μ)
    (hinv : ∀ i x, (∫ y, phaseFourier μ b (f i) y * conj (b x y : ℂ) ∂μ) = f i x)
    (h : HasWignerDecay μ b f) : HasTestDecay f := by
  have hm' (y) : Measurable fun x => (b x y : ℂ) := hm.comp (measurable_id.prodMk measurable_const)
  unfold HasTestDecay
  refine HasSplitDecay.of_marginal hμ
    (fun (t : ι × (E × H)) z => phaseWigner μ b (f t.1) (t.2 + t.2) z) ?_ (fun t =>
      norm_sq_le_integral_phaseWigner_of_inversion μ b _ hb hb' hm' (hfm t.1) (hf t.1) hs hm
        (hFm t.1) (hF t.1) (hinv t.1) t.2)
  unfold HasWignerDecay at h
  refine h.pullback (fun t : (ι × (E × H)) × (E × H) => (t.1.1,t.1.2 + t.1.2,t.2)) _ _ _ ?_ (fun _ => le_rfl) 1 le_rfl ?_
  · intro K hK
    let R := fun t : H × H => (r t.1,t.2)
    refine ⟨R '' K, hK.image (by unfold R; fun_prop), fun t ht => ⟨_,ht,?_⟩⟩
    simp [R,hr']
  · intro t
    simp only [Prod.norm_def, Prod.fst_add, one_mul]
    exact max_le_max (norm_le_double _) le_rfl

end Langlands.Global.WeilSiegel
