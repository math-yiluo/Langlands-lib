import Langlands.Endoscopy.Generic.RowFourier
import Langlands.Endoscopy.LieTrace.ColumnSpanProof

/-! # Interpolation on common regular parameters -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis MeasureTheory Filter LieTrace

universe y z i o
namespace RowFourier

variable {I : Type i} {Ω : Type o} [MeasurableSpace Ω] {m : Measure Ω}

/-- Coordinatewise integration preserves any finite-dimensional subspace,
including when the set of coordinates is infinite. -/
private theorem integrate (W : Submodule ℂ (I → ℂ)) [FiniteDimensional ℂ W]
    (r : Ω → I → ℂ) (hr : ∀ w, r w ∈ W) (hi : ∀ i, Integrable (fun w => r w i) m) :
    (fun i => ∫ w, r w i ∂m) ∈ W := by
  let a := fun i => ∫ w, r w i ∂m
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W a).mp
  intro l hl
  obtain ⟨s, c, hc⟩ := ColumnSpan.coordinates (W ⊔ Submodule.span ℂ {a}) l
  rw [hc _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton a)))]
  calc
    _ = ∫ w, ∑ i ∈ s, c i * r w i ∂m := by
      rw [integral_finsetSum s (f := fun i w => c i * r w i) (fun i _ => (hi i).const_mul _)]
      exact Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm
    _ = 0 := by
      apply integral_eq_zero_of_ae
      exact Eventually.of_forall fun w => (hc _ (Submodule.mem_sup_left (hr w))).symm.trans
        ((W.mem_dualAnnihilator l).mp hl _ (hr w))

variable {Y : Type y} [TopologicalSpace Y] {Z : Type z} [TopologicalSpace Z]
    {A : I → Distribution Y} {B : I → Distribution Z}
    {T : Module.End ℂ (SchwartzBruhat Y)} {U : Module.End ℂ (SchwartzBruhat Z)}
    {γ : ℂ} [TopologicalSpace Ω] {p : Ω → I} {k : I → Ω → ℂ}

private theorem interpolate (h : RowKernel A B T U γ m p k) (i : I)
    (P : Finset (SchwartzBruhat Y)) (Q : Finset (SchwartzBruhat Z)) :
    ∃ S : Finset I, ∃ c : I → ℂ,
      (∀ f ∈ P, γ * A i (T f) = ∑ j ∈ S, c j * A j f) ∧
      (∀ g ∈ Q, B i (U g) = ∑ j ∈ S, c j * B j g) := by
  classical
  let row : I → (↥P ⊕ ↥Q) → ℂ := fun j => Sum.elim (fun f => A j f) (fun g => B j g)
  let W := Submodule.span ℂ (Set.range row)
  have hmem := integrate (m := m) W (fun w => k i w • row (p w))
    (fun w => W.smul_mem _ (Submodule.subset_span (Set.mem_range_self _)))
    (fun x => by
      cases x with
      | inl f => exact (h.2.1 i f).1
      | inr g => exact (h.2.2 i g).1)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  refine ⟨c.support, c, ?_, ?_⟩
  · intro f hf
    rw [(h.2.1 i f).2]
    simpa only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row, Sum.elim_inl]
      using (congrFun hc (Sum.inl ⟨f,hf⟩)).symm
  · intro g hg
    rw [(h.2.2 i g).2]
    simpa only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row, Sum.elim_inr]
      using (congrFun hc (Sum.inr ⟨g,hg⟩)).symm

/-- Realize a column on the bounded family by testing close enough to its
parameter to control each of the finitely many coordinates in a separator. -/
private theorem column (h : RowKernel A B T U γ m p k) (s : Set I) {L : Set Z}
    (w : Ω) (hw : ∀ N ∈ 𝓝 w, ∃ g ∈ SchwartzBruhat.supportedIn L,
      (∀ v ∉ N, B (p v) g = 0) ∧ (∫ v, B (p v) g ∂m) ≠ 0)
    (hfin : FiniteDimensional ℂ ((SchwartzBruhat.supportedIn L).map
      ((LinearMap.pi fun i : s => B i).comp U))) :
    (fun i : s => k i w) ∈ (SchwartzBruhat.supportedIn L).map
      ((LinearMap.pi fun i : s => B i).comp U) := by
  let W := (SchwartzBruhat.supportedIn L).map ((LinearMap.pi fun i : s => B i).comp U)
  let a := fun i : s => k i w
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W a).mp
  intro l hl
  obtain ⟨S, c, hc⟩ := ColumnSpan.coordinates (W ⊔ Submodule.span ℂ {a}) l
  have hev : ∀ᶠ v in 𝓝 w, ∀ i ∈ S, k i v = k i w :=
    (eventually_all_finset S).mpr fun i _ => h.1 i w
  obtain ⟨g, hg, hz, hne⟩ := hw {v | ∀ i ∈ S, k i v = k i w} hev
  have hm : (fun i : s => B i (U g)) ∈ W := ⟨g, hg, rfl⟩
  have he (i : s) (hi : i ∈ S) : B i (U g) = a i * ∫ v, B (p v) g ∂m := by
    rw [(h.2.2 i g).2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    by_cases hv : ∀ j ∈ S, k j v = k j w
    · exact congrArg (· * B (p v) g) (hv i hi)
    · dsimp only
      rw [hz v hv, mul_zero, mul_zero]
  apply (mul_eq_zero.mp (show l a * (∫ v, B (p v) g ∂m) = 0 from ?_)).resolve_right hne
  rw [hc _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton a))), Finset.sum_mul]
  have hzero := (W.mem_dualAnnihilator l).mp hl _ hm
  rw [hc _ (Submodule.mem_sup_left hm)] at hzero
  refine Eq.trans (Finset.sum_congr rfl ?_) hzero
  intro i hi
  rw [mul_assoc, ← he i hi]

private theorem transfer [AddCommGroup Z]
    (h : RowKernel A B T U γ m p k) (patches : RowPatches A B m p)
    (bounds : RowBounds A B) (per : CommonPeriods U)
    (f : SchwartzBruhat Y) : ∃ g, ∀ i, γ * A i (T f) = B i g := by
  classical
  obtain ⟨s, V, hV, hhowe, hsource, hin, hout⟩ :=
    bounds _ (Hecke.TestFunction.isCompact_support (T f))
  obtain ⟨L, hL, hp⟩ := patches _ (Hecke.TestFunction.isCompact_support f)
  let W := (SchwartzBruhat.supportedIn L).map ((LinearMap.pi fun i : s => B i).comp U)
  have hf : FiniteDimensional ℂ W := ColumnSpan.finite_image per hhowe hL
  let r := fun w (i : s) => k i w * A (p w) f
  have hr (w : Ω) : r w ∈ W := by
    by_cases ha : A (p w) f = 0
    · simpa only [r, ha, mul_zero, Pi.zero_def] using W.zero_mem
    · have hcol := column h s w (hp w ⟨f, fun _ hx => hx, ha⟩) hf
      simpa only [Pi.smul_def, smul_eq_mul, mul_comm, r] using W.smul_mem (A (p w) f) hcol
  obtain ⟨g, -, hg⟩ := integrate W r hr (fun i => (h.2.1 i f).1)
  refine ⟨SchwartzBruhat.cutoff hV (U g), fun i => ?_⟩
  by_cases hi : i ∈ s
  · rw [hin i hi, (h.2.1 i f).2]
    exact (congrFun hg ⟨i, hi⟩).symm
  · rw [hout i hi, hsource i hi (T f) (fun _ hx => hx), mul_zero]

private theorem onto [AddCommGroup Y] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    [CompactOpenExhaustion Y] (dY : Measure Y) [dY.IsAddHaarMeasure]
    {e : Y → Y → ℂ} (he : IsSelfDualBicharacter e) (hγ : γ ≠ 0)
    (f : SchwartzBruhat Y) : ∃ g, γ • bicharacterFourierSB dY he g = f := by
  obtain ⟨c, hc, hinv⟩ := exists_pos_bicharacterFourier_bicharacterFourier dY he
  let r := Hecke.TestFunction.pullback (Homeomorph.neg Y) f
  let g := bicharacterFourierSB dY he r
  have h : bicharacterFourierSB dY he g = (c : ℂ) • f := by
    apply Subtype.ext
    funext x
    change bicharacterFourier dY e (bicharacterFourier dY e (r : Y → ℂ)) x = (c : ℂ) * f x
    rw [hinv _ r.property x]
    change (c : ℂ) * f (- -x) = _
    rw [neg_neg]
  exact ⟨γ⁻¹ • (c : ℂ)⁻¹ • g, by
    rw [map_smul, map_smul, h, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hc.ne'),
      smul_inv_smul₀ hγ]⟩

end RowFourier

/-- A common kernel gives simultaneous transfer. On finite lists of tests,
one row combination interpolates both the scaled source Fourier evaluations
and the target Fourier evaluations. -/
theorem rowFourier : RowFourierStatement.{y,z,i,o} := by
  intro Y _ _ _ _ _ _ _ _ Z _ _ _ _ _ _ I A B dY _ e he dZ _ e' he' γ Ω _ _ m p k
    T U hγ h patches bounds
  refine ⟨?_, RowFourier.interpolate h⟩
  have per : CommonPeriods U := by
    intro K hK
    obtain ⟨M, hc, -, hM⟩ := CompactOpenExhaustion.exists_superset K hK
    exact ⟨he'.annihilator M, he'.isOpen_annihilator hc,
      fun f hf => bicharacterFourierSB_annihilatorInvariant dZ he' M f (fun x hx => hM (hf x hx))⟩
  intro φ
  obtain ⟨f, rfl⟩ := RowFourier.onto dY he hγ φ
  obtain ⟨g, hg⟩ := RowFourier.transfer h patches bounds per f
  exact ⟨g, fun j => by rw [map_smul, smul_eq_mul]; exact hg j⟩

end Langlands.Endoscopy.Generic
