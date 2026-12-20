import Langlands.Endoscopy.UnitaryGerm

/-! # Regularity and inversion for meromorphic families on the unitary axis -/

noncomputable section
namespace Langlands.Endoscopy.UnitaryGerm
open Filter Topology LocalFactor

universe u v w

variable {V : Type u} [AddCommGroup V] [Module ℂ V]
  {W : Type v} [AddCommGroup W] [Module ℂ W]
  {X : Type w} [AddCommGroup X] [Module ℂ X]
  {R : ℂ → V →ₗ[ℂ] W} {r : V →ₗ[ℂ] W}

private theorem ext_dual {x y : V} (h : ∀ l : Module.Dual ℂ V, l x = l y) : x = y := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  exact fun l => by rw [map_sub, h, sub_self]

private theorem finite_expansion {f : ℂ → W} {F : Filter ℂ}
    (h : ∃ U : Submodule ℂ W, FiniteDimensional ℂ U ∧ ∀ᶠ z in F, f z ∈ U) :
    ∃ (n : ℕ) (b : Fin n → W) (c : Fin n → Module.Dual ℂ W),
      ∀ᶠ z in F, ∑ i, c i (f z) • b i = f z := by
  obtain ⟨U, hU, hf⟩ := h
  let b := Module.finBasis ℂ U
  choose c hc using fun i => LinearMap.exists_extend (b.coord i)
  refine ⟨_, fun i => U.subtype (b i), c, ?_⟩
  filter_upwards [hf] with z hz
  let y : U := ⟨f z, hz⟩
  have he (i) : c i (f z) = b.repr y i := LinearMap.congr_fun (hc i) y
  simp_rw [he]
  simpa only [map_sum, map_smul, Submodule.subtype_apply, y] using congrArg U.subtype (b.sum_repr y)

/-- Bound the restriction of an arbitrary algebraic functional to one
finite-dimensional image, using the norm from the positive form. -/
private theorem no_pole (B : InnerProductSpace.Core ℂ W) (x : V) (hR : MeromorphicFamily R)
    (C : ℂ) (hB : ∃ᶠ z in 𝓝[≠] (0 : ℂ), B.inner (R z x) (R z x) = C)
    (l : Module.Dual ℂ W) : ∃ a, Tendsto (fun z => l (R z x)) (𝓝[≠] (0 : ℂ)) (𝓝 a) := by
  obtain ⟨⟨U, hU, hf⟩, hm⟩ := hR x
  let _ : NormedAddCommGroup W := @InnerProductSpace.Core.toNormedAddCommGroup ℂ W _ _ _ B
  let _ : InnerProductSpace ℂ W := InnerProductSpace.ofCore B.toCore
  let T := LinearMap.toContinuousLinearMap (l.comp U.subtype)
  apply (tendsto_nhds_iff_meromorphicOrderAt_nonneg (hm l)).mpr
  by_contra! hneg
  have htop : Tendsto (fun z => ‖l (R z x)‖) (𝓝[≠] (0 : ℂ)) atTop :=
    tendsto_norm_atTop_iff_cobounded.mpr (tendsto_cobounded_of_meromorphicOrderAt_neg hneg)
  obtain ⟨z, ⟨hz, hu⟩, hlt⟩ := ((hB.and_eventually hf).and_eventually
    (htop.eventually (eventually_gt_atTop (‖T‖ * Real.sqrt C.re)))).exists
  have hn : ‖(⟨R z x, hu⟩ : U)‖ = Real.sqrt C.re := by
    change Real.sqrt (B.inner (R z x) (R z x)).re = _
    rw [hz]
  exact hlt.not_ge ((T.le_opNorm ⟨R z x, hu⟩).trans_eq (by rw [hn]))

private theorem exists_limit (B : InnerProductSpace.Core ℂ W) (hR : MeromorphicFamily R)
    (x : V) (C : ℂ) (hB : ∃ᶠ z in 𝓝[≠] (0 : ℂ), B.inner (R z x) (R z x) = C) :
    ∃ y : W, ∀ l : Module.Dual ℂ W, Tendsto (fun z => l (R z x)) (𝓝[≠] (0 : ℂ)) (𝓝 (l y)) := by
  obtain ⟨n, b, c, he⟩ := finite_expansion (f := fun z => R z x) (hR x).1
  choose a ha using fun i => no_pole B x hR C hB (c i)
  refine ⟨∑ i, a i • b i, fun l => ?_⟩
  simp only [map_sum, map_smul, smul_eq_mul]
  refine (tendsto_finsetSum _ (fun i _ => (ha i).mul_const (l (b i)))).congr' ?_
  filter_upwards [he] with z hz
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg l hz

theorem Value.limit (h : Value R r) (x : V) (l : Module.Dual ℂ W) :
    Tendsto (fun z => l (R z x)) (𝓝[≠] (0 : ℂ)) (𝓝 (l (r x))) := by
  obtain ⟨f, hf, he, hg⟩ := h x l
  rw [← he]
  exact (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hg.symm

/-- The coefficient limits give a single linear operator on the original spaces. -/
theorem exists_value (A : InnerProductSpace.Core ℂ V) (B : InnerProductSpace.Core ℂ W)
    (hR : MeromorphicFamily R)
    (h : ∀ x, ∃ᶠ z in 𝓝[≠] (0 : ℂ), B.inner (R z x) (R z x) = A.inner x x) :
    ∃ r, Value R r := by
  choose y hy using fun x => exists_limit B hR x _ (h x)
  let r : V →ₗ[ℂ] W := {
    toFun := y
    map_add' := by
      intro x x'
      apply ext_dual
      intro l
      rw [map_add]
      exact tendsto_nhds_unique_of_eventuallyEq (hy (x + x') l) ((hy x l).add (hy x' l))
        (.of_forall (fun z => by simp))
    map_smul' := by
      intro c x
      apply ext_dual
      intro l
      simp only [map_smul, RingHom.id_apply, smul_eq_mul]
      exact tendsto_nhds_unique_of_eventuallyEq (hy (c • x) l) ((hy x l).const_mul c)
        (.of_forall (fun z => by simp)) }
  refine ⟨r, fun x l => ?_⟩
  have hm := (hR x).2 l
  have hn := (tendsto_nhds_iff_meromorphicOrderAt_nonneg hm).mp ⟨_, hy x l⟩
  obtain ⟨g, hg, he⟩ := hm.meromorphicOrderAt_nonneg_iff.mp hn
  exact ⟨g, hg, tendsto_nhds_unique (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hy x l).congr' he), he⟩

/-- Specialize a composite by expanding the inner family at each input vector. -/
theorem Value.limit_comp {S : ℂ → W →ₗ[ℂ] X} {s : W →ₗ[ℂ] X}
    (hS : Value S s) (hR : Value R r) (hm : MeromorphicFamily R) (x : V)
    (l : Module.Dual ℂ X) :
    Tendsto (fun z => l (S z (R z x))) (𝓝[≠] (0 : ℂ)) (𝓝 (l (s (r x)))) := by
  obtain ⟨n, b, c, he⟩ := finite_expansion (f := fun z => R z x) (hm x).1
  have e : ∑ i, c i (r x) * l (s (b i)) = l (s (r x)) := by
    refine tendsto_nhds_unique_of_eventuallyEq
      (tendsto_finsetSum _ (fun i _ => (hR.limit x (c i)).mul_const (l (s (b i)))))
      (hR.limit x (l.comp s)) ?_
    filter_upwards [he] with z hz
    simpa only [map_sum, map_smul, smul_eq_mul, LinearMap.comp_apply] using
      congrArg (fun y => l (s y)) hz
  rw [← e]
  refine (tendsto_finsetSum _ (fun i _ => (hR.limit x (c i)).mul (hS.limit (b i) l))).congr' ?_
  filter_upwards [he] with z hz
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (fun y => l (S z y)) hz

theorem axis_le : axis ≤ 𝓝[≠] (0 : ℂ) := by
  change Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ))
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa using (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mul_const
      Complex.I
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero

theorem frequent_of_axis {P : ℂ → Prop} (h : ∀ᶠ z in axis, P z) :
    ∃ᶠ z in 𝓝[≠] (0 : ℂ), P z := by
  have : axis.NeBot := by unfold axis; infer_instance
  exact h.frequently.filter_mono axis_le

variable {A : InnerProductSpace.Core ℂ V} {B : InnerProductSpace.Core ℂ W}
  {S : ℂ → W →ₗ[ℂ] V}

theorem AxisLaws.symm (h : AxisLaws A B R S) : AxisLaws B A S R := by
  refine ⟨h.2.1, h.1, fun y x => ?_⟩
  filter_upwards [h.2.2 x y] with z hz
  rw [← A.conj_inner_symm (S z y) x, ← B.conj_inner_symm y (R z x), hz]

/-- For each input, intersect only the finitely many adjunction tests needed
to substitute the varying output into the second argument. -/
theorem AxisLaws.diagonal (h : AxisLaws A B R S) (hm : MeromorphicFamily R) (x : V) :
    ∀ᶠ z in axis, B.inner (R z x) (R z x) = A.inner x x := by
  obtain ⟨n, b, c, he⟩ := finite_expansion (f := fun z => R z x) (hm x).1
  have ha : ∀ᶠ z in axis, ∀ i, B.inner (R z x) (b i) = A.inner x (S z (b i)) :=
    Filter.eventually_all.mpr fun i => h.2.2 x (b i)
  filter_upwards [he.filter_mono axis_le, ha, h.1 x] with z hz haz hx
  let _ : NormedAddCommGroup W := @InnerProductSpace.Core.toNormedAddCommGroup ℂ W _ _ _ B
  let _ : InnerProductSpace ℂ W := InnerProductSpace.ofCore B.toCore
  let _ : NormedAddCommGroup V := @InnerProductSpace.Core.toNormedAddCommGroup ℂ V _ _ _ A
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore A.toCore
  let l : Module.Dual ℂ W := innerₛₗ ℂ (R z x)
  let m : Module.Dual ℂ W := (innerₛₗ ℂ x).comp (S z)
  have hb : ∀ i, l (b i) = m (b i) := haz
  suffices l (R z x) = m (R z x) by
    change B.inner (R z x) (R z x) = A.inner x (S z (R z x)) at this
    rwa [hx] at this
  rw [← hz]
  simp only [map_sum, map_smul, hb]

private theorem specialize_left {s : W →ₗ[ℂ] V}
    (hS : Value S s) (hR : Value R r) (hm : MeromorphicFamily R)
    (h : ∀ x, ∀ᶠ z in axis, S z (R z x) = x) (x : V) : s (r x) = x := by
  refine ext_dual fun l => tendsto_nhds_unique_of_frequently_eq
    (hS.limit_comp hR hm x l) tendsto_const_nhds ?_
  exact (frequent_of_axis (h x)).mono fun z hz => congrArg l hz

theorem specialization : SpecializationStatement.{u,v} := by
  intro V _ _ W _ _ A B R S hR hS h
  obtain ⟨r, hr⟩ := exists_value A B hR fun x => frequent_of_axis (h.diagonal hR x)
  obtain ⟨s, hs⟩ := exists_value B A hS fun y => frequent_of_axis (h.symm.diagonal hS y)
  let e : V ≃ₗ[ℂ] W := {
    toLinearMap := r
    invFun := s
    left_inv := specialize_left hs hr hR h.1
    right_inv := specialize_left hr hs hS h.2.1 }
  exact ⟨e, hr, hs⟩

theorem Continued.meromorphicFamily (h : Continued R) (hf : LocallyFinite R) :
    MeromorphicFamily R := by
  intro x
  obtain ⟨U, hU, hx⟩ := hf x
  exact ⟨⟨U, hU, hx.filter_mono nhdsWithin_le_nhds⟩, fun l => (h x l).1⟩

theorem Value.eq_of_continued (h : Value R r) (hc : Continued R) : R 0 = r := by
  apply LinearMap.ext
  intro x
  exact ext_dual fun l => (hc x l).2 _ (h.limit x l)

theorem Value.regular (h : Value R r) (hc : Continued R) : Regular R := by
  intro x l
  obtain ⟨g, hg, hg0, he⟩ := h x l
  apply hg.congr
  exact eventuallyEq_nhds_of_eventuallyEq_nhdsNE he.symm
    (hg0.trans ((hc x l).2 _ (h.limit x l)).symm)

/-- For families assigned their limits wherever these exist, the central maps
themselves are mutually inverse and all coefficients are analytic. -/
theorem regular_bijective (hR : Continued R) (hS : Continued S) (fR : LocallyFinite R)
    (fS : LocallyFinite S) (h : AxisLaws A B R S) :
    Regular R ∧ Regular S ∧ Function.LeftInverse (S 0) (R 0) ∧
      Function.RightInverse (S 0) (R 0) ∧ Function.Bijective (R 0) := by
  obtain ⟨e, hr, hs⟩ := specialization A B R S
    (hR.meromorphicFamily fR) (hS.meromorphicFamily fS) h
  refine ⟨hr.regular hR, hs.regular hS, ?_⟩
  rw [hr.eq_of_continued hR, hs.eq_of_continued hS]
  exact ⟨e.symm_apply_apply, e.apply_symm_apply, e.bijective⟩

theorem Regular.comp {T : ℂ → W →ₗ[ℂ] X} (hT : Regular T) (hR : Regular R)
    (fR : LocallyFinite R) : Regular (fun z => (T z).comp (R z)) := by
  intro x l
  obtain ⟨n, b, c, he⟩ := finite_expansion (f := fun z => R z x) (fR x)
  have ha : AnalyticAt ℂ (fun z => ∑ i, c i (R z x) * l (T z (b i))) 0 :=
    Finset.analyticAt_fun_sum _ fun i _ => (hR x (c i)).mul (hT (b i) l)
  apply ha.congr
  filter_upwards [he] with z hz
  simpa only [map_sum, map_smul, smul_eq_mul, LinearMap.comp_apply] using
    congrArg (fun y => l (T z y)) hz

theorem LocallyFinite.comp {T : ℂ → W →ₗ[ℂ] X} (fT : LocallyFinite T) (fR : LocallyFinite R) :
    LocallyFinite (fun z => (T z).comp (R z)) := by
  intro x
  obtain ⟨n, b, c, he⟩ := finite_expansion (f := fun z => R z x) (fR x)
  choose U hU hm using fun i => fT (b i)
  refine ⟨⨆ i, U i, inferInstance, ?_⟩
  filter_upwards [he, Filter.eventually_all.mpr hm] with z hz h
  change T z (R z x) ∈ ⨆ i, U i
  rw [← hz, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ ((le_iSup U i : U i ≤ ⨆ i, U i) (h i))

end Langlands.Endoscopy.UnitaryGerm
