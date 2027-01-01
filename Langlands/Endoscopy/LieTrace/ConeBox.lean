import Langlands.Endoscopy.LieTrace.ConeChart
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-! # Invariant compact open boxes and local extension -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace.Cone
open Filter Set Metric MeasureTheory HarmonicAnalysis Hecke.TestFunction ConicGerm
open scoped _root_.Topology NNReal ENNReal

section Diagonal
variable {W : Type} [NormedAddCommGroup W]

/-- Shrink the transverse neighborhood using coordinates in a basis of eigenvectors. -/
lemma diagonal {F : Type} [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
    [NormedSpace F W] [FiniteDimensional F W] {ι : Type} [Fintype ι] (b : Module.Basis ι F W)
    (H : W ≃ₗ[F] W) (d : ι → F) (hd : ∀ i, ‖d i‖ < 1) (hb : ∀ i, H (b i) = d i • b i)
    {N : Set W} (hn : N ∈ 𝓝 0) :
    ∃ V ⊆ N, IsCompact V ∧ IsClopen V ∧ 0 ∈ V ∧ MapsTo H V V ∧
      ∀ T ∈ 𝓝 (0 : W), ∀ᶠ n : ℕ in atTop, ∀ w ∈ V, H^[n] w ∈ T := by
  classical
  let e := b.equivFun.toContinuousLinearEquiv
  have he (i : ι) (w : W) : e (H w) i = d i * e w i := by
    let f := (LinearMap.proj i : (ι → F) →ₗ[F] F).comp b.equivFun.toLinearMap
    have eq : f.comp H.toLinearMap = d i • f := by
      apply b.ext
      intro j
      change f (H (b j)) = d i * f (b j)
      rw [hb, map_smul, smul_eq_mul]
      by_cases h : j = i
      · rw [h]
      · simp [f, h]
    exact LinearMap.congr_fun eq w
  have h0 := e.symm.continuous.tendsto 0
  rw [map_zero] at h0
  obtain ⟨r, hr, hu⟩ := nhds_basis_closedBall.mem_iff.mp (h0 hn)
  let V := e ⁻¹' closedBall (0 : ι → F) r
  have hv {w : W} : w ∈ V ↔ ∀ i, ‖e w i‖ ≤ r := by
    simp only [V, mem_preimage, mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr.le]
  refine ⟨V, fun w hw => ?_, e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _),
    ⟨isClosed_closedBall.preimage e.continuous,
      (IsUltrametricDist.isOpen_closedBall _ hr.ne').preimage e.continuous⟩,
    by simp [V, hr.le], ?_, ?_⟩
  · simpa using (show e.symm (e w) ∈ N from hu hw)
  · intro w hw
    refine hv.mpr fun i => ?_
    rw [he, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hd i).le).trans (hv.mp hw i)
  · intro T hT
    obtain ⟨s, hs, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (h0 hT)
    have ht : ∀ᶠ n : ℕ in atTop, ∀ i, ‖d i‖ ^ n * r ≤ s := by
      apply eventually_all.mpr
      intro i
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (hd i)).mul_const r
      exact h.eventually (ge_mem_nhds (by simpa using hs))
    filter_upwards [ht] with n hn w hw
    suffices e (H^[n] w) ∈ closedBall (0 : ι → F) s by
      simpa using (show e.symm (e (H^[n] w)) ∈ T from hsub this)
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hs.le]
    intro i
    have he' (k : ℕ) : e (H^[k] w) i = d i ^ k * e w i := by
      induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', he, ih, pow_succ', mul_assoc]
    rw [he', norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (hv.mp hw i) (by positivity)).trans (hn i)

end Diagonal

section Box
variable {P W Y : Type} [NormedAddCommGroup P] [NormedAddCommGroup W]
  [NormedAddCommGroup Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A property of the two images that suffices for comparing their test integrals. -/
def Related (D : Distribution Y) (x z : Y) : Prop :=
  ∃ y : Y, ∃ k l : Y → Y, Isometry k ∧ Isometry l ∧ ScalesOn D univ k 1 ∧
    ScalesOn D univ l 1 ∧ x = k y ∧ z = l y

private lemma move {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {ν : Measure Y} (φ : X ≃ₜ Y) (hm : μ.map φ = ν) (H : X ≃ₜ X)
    {b : ℝ≥0} (hb : μ.map H.symm = b • μ) :
    ν.map (φ.symm.trans (H.trans φ)).symm = b • ν := by
  rw [← hm, Measure.map_map (Homeomorph.measurable _) φ.measurable]
  have eq : (φ.symm.trans (H.trans φ)).symm ∘ φ = φ ∘ H.symm := by ext; simp
  rw [eq, ← Measure.map_map φ.measurable H.symm.measurable, hb,
    Measure.map_smul _ φ.measurable.aemeasurable]

private lemma quasi {μ : Measure Y} (e : Y ≃ₜ Y) {b : ℝ≥0} (hb : b ≠ 0)
    (he : μ.map e.symm = b • μ) : QuasiMeasurePreserving e μ μ := by
  have he' := congrArg (fun m : Measure Y => m.map e) he
  change (μ.map e.symm).map e = (b • μ).map e at he'
  rw [Measure.map_map e.measurable e.symm.measurable,
    show e ∘ e.symm = id by ext; simp, Measure.map_id,
    Measure.map_smul _ e.measurable.aemeasurable] at he'
  refine ⟨e.measurable, ?_⟩
  conv_rhs => rw [he']
  exact Measure.absolutelyContinuous_smul (by exact_mod_cast hb : (b : ℝ≥0∞) ≠ 0)

omit [MeasurableSpace Y] [BorelSpace Y] in
private lemma stable (φ : P × W ≃ₜ Y) (H : W ≃ₜ W) {U : Set P} {V : Set W}
    (hh : ∀ T ∈ 𝓝 (0 : W), ∀ᶠ n : ℕ in atTop, ∀ w ∈ V, H^[n] w ∈ T)
    (f : SchwartzBruhat Y) : ∃ g : Y → ℂ, ∀ᶠ n : ℕ in atTop,
    ∀ x ∈ φ '' (U ×ˢ V), f ((φ.symm.trans (((Homeomorph.refl P).prodCongr H).trans φ))^[n] x) = g x := by
  let e := φ.symm.trans (((Homeomorph.refl P).prodCongr H).trans φ)
  have h := eventually_add_eq_of_mem_schwartzBruhatSubmodule (pullback φ f).property
  have ht : Tendsto (fun w : W => ((0 : P), w)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto _
  refine ⟨fun y => f (φ ((φ.symm y).1, 0)), ?_⟩
  filter_upwards [hh _ (ht h)] with n hn
  rintro _ ⟨⟨p,w⟩, ⟨_, hw⟩, rfl⟩
  have eq (k : ℕ) : e^[k] (φ (p,w)) = φ (p,H^[k] w) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; simp [e]
  rw [eq, φ.symm_apply_apply]
  simpa using hn w hw (p,0)

variable [ProperSpace Y] [IsUltrametricDist Y] [TotallyDisconnectedSpace Y]
  [ProperSpace P] [IsUltrametricDist P] [MeasurableSpace P] [BorelSpace P]
  [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]

/-- Transfer the ambient equation to transverse scaling in a slice box.
The same argument handles the zero reference measure. -/
lemma box (μ : Measure Y) [μ.IsAddHaarMeasure] (ρ : Measure Y) [SigmaFinite ρ]
    (hρ : ρ = μ ∨ ρ = 0) (D E : Distribution Y) (c : ℂ) (hE : ∀ y, DensityAt ρ E y)
    (A : Y ≃ₜ Y) (H : W ≃ₜ W) (φ : P × W ≃ₜ Y) (ν : Measure (P × W)) (hφ : ν.map φ = μ)
    (a b : ℝ≥0) (ha : a ≠ 0) (hb : b ≠ 0) (s B : ℂ)
    (hs : ((a : ℝ) : ℂ) * B = ((b : ℝ) : ℂ) * s) (hB : ‖B * c‖ < 1)
    (hA : μ.map A.symm = a • μ) (hH : ν.map ((Homeomorph.refl P).prodCongr H).symm = b • ν)
    (hD : ∀ f : SchwartzBruhat Y, D (pullback A.symm f) = s * (E f + c * D f))
    (hV : ∀ N ∈ 𝓝 (0 : W), ∃ V ⊆ N, IsCompact V ∧ IsClopen V ∧ 0 ∈ V ∧ MapsTo H V V ∧
      ∀ T ∈ 𝓝 (0 : W), ∀ᶠ n : ℕ in atTop, ∀ w ∈ V, H^[n] w ∈ T)
    (hl : ∀ᶠ x : P × W in 𝓝 0, Related D (A (φ x)) (φ (x.1, H x.2)) ∧
      (x.2 ≠ 0 → DensityAt ρ D (φ x))) (h0 : H 0 = 0) : DensityAt ρ D (φ 0) := by
  let e := φ.symm.trans (((Homeomorph.refl P).prodCongr H).trans φ)
  have he (p : P) (w : W) : e (φ (p,w)) = φ (p, H w) := by simp [e]
  have hem : μ.map e.symm = b • μ := move φ hφ _ hH
  have heρ : QuasiMeasurePreserving e ρ ρ := by
    apply quasi e hb
    rcases hρ with rfl | rfl
    · exact hem
    · simp
  obtain ⟨M, hM, N, hN, hMN⟩ := mem_nhds_prod_iff.mp hl
  obtain ⟨r, hr, hU⟩ := nhds_basis_closedBall.mem_iff.mp hM
  let U := closedBall (0 : P) r
  obtain ⟨V, hVN, hvc, hvo, hv0, hh, ht⟩ := hV N hN
  have hc : IsCompact (U ×ˢ V) := (isCompact_closedBall _ _).prod hvc
  have ho : IsOpen (U ×ˢ V) := (IsUltrametricDist.isOpen_closedBall _ hr.ne').prod hvo.2
  have hK := hc.image φ.continuous
  refine extend e heρ B c hB hK ⟨hK.isClosed, φ.isOpenMap _ ho⟩ ?_ (fun x _ => hE x) ?_ ?_
    (stable φ H ht) ⟨0, ⟨mem_closedBall_self hr.le, hv0⟩, rfl⟩
  · rintro _ ⟨_, ⟨⟨p,w⟩, ⟨hp,hw⟩, rfl⟩, rfl⟩
    exact ⟨(p, H w), ⟨hp, hh hw⟩, (he p w).symm⟩
  · rintro _ ⟨⟨⟨p,w⟩, ⟨hp,hw⟩, rfl⟩, hn⟩
    apply (hMN (show (p,w) ∈ M ×ˢ N from ⟨hU hp, hVN hw⟩)).2
    intro hw0
    exact hn ⟨_, ⟨(p,w), ⟨hp,hw⟩, rfl⟩, by rw [he, show w = 0 from hw0, h0]⟩
  · intro f hf
    apply mul_left_cancel₀ (show ((a : ℝ) : ℂ) ≠ 0 by exact_mod_cast ha)
    have hrel : ∀ y ∈ Function.support f, Related D (A y) (e y) := by
      intro y hy
      obtain ⟨⟨p,w⟩, ⟨hp,hw⟩, rfl⟩ := hf hy
      rw [he]
      exact (hMN (show (p,w) ∈ M ×ˢ N from ⟨hU hp, hVN hw⟩)).1
    rw [← compare μ D A e a b hA hem f hrel, hD, ← mul_assoc, ← hs, mul_assoc]

end Box
end Langlands.Endoscopy.LieTrace.Cone
