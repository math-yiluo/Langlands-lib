import Langlands.Stabilization.Local.SpectralMeasure

/-! # Fundamental box and character integrals for the height torus -/

noncomputable section
open Classical Complex MeasureTheory TopologicalSpace
open scoped Real

namespace Langlands.Stabilization.Local.Spectral

universe u
variable {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}

private theorem eval_continuous (x : V) : Continuous (fun l : V →ₗ[ℝ] ℝ => l x) :=
  (continuous_apply x).comp (show Continuous (dualValues (V := V)) from continuous_induced_dom)

/-- The real periods form a closed subgroup even without the full lattice hypothesis. -/
theorem periods_closed (Λ : AddSubgroup V) : IsClosed (periods Λ : Set (V →ₗ[ℝ] ℝ)) := by
  have he : (periods Λ : Set (V →ₗ[ℝ] ℝ)) =
      ⋂ x : Λ, (fun l : V →ₗ[ℝ] ℝ => l x / (2 * π)) ⁻¹' Set.range ((↑) : ℤ → ℝ) := by
    ext l
    change (∀ x : Λ, ∃ n : ℤ, l x = n * (2 * π)) ↔ _
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_range]
    exact forall_congr' fun _ => exists_congr fun _ => by
      rw [eq_div_iff (show (2 : ℝ) * π ≠ 0 by positivity), eq_comm]
  rw [he]
  exact isClosed_iInter fun x =>
    Real.isClosed_range_intCast.preimage ((eval_continuous (x : V)).div_const _)

private theorem constr_continuous {n : ℕ} (b : Module.Basis (Fin n) ℝ V) :
    Continuous (fun f : Fin n → ℝ => b.constr ℝ f : (Fin n → ℝ) → (V →ₗ[ℝ] ℝ)) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro x
  change Continuous (fun f : Fin n → ℝ => b.constr ℝ f x)
  simp only [Module.Basis.constr_apply_fintype]
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).const_smul (b.equivFun x i)

private theorem period_on_span {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (l : V →ₗ[ℝ] ℝ)
    (hl : ∀ i, ∃ a : ℤ, l (b i) = a * (2 * π)) :
    l ∈ periods (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
  rintro ⟨x, hx⟩
  change x ∈ Submodule.span ℤ (Set.range b) at hx
  change ∃ a : ℤ, l x = a * (2 * π)
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hl i
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨c, hc⟩ := hy
    exact ⟨a + c, by rw [map_add, ha, hc, Int.cast_add, add_mul]⟩
  | smul k x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨k * a, by rw [map_zsmul, zsmul_eq_mul, ha, Int.cast_mul, mul_assoc]⟩

/-- The image of the closed box of basis values from zero to `2 * π` covers the quotient. -/
theorem FullLattice.compact (h : FullLattice Λ) : CompactSpace (RealTorus Λ) := by
  obtain ⟨n, b, rfl⟩ := h
  let L := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  let q : (Fin n → ℝ) → RealTorus L := fun f => QuotientAddGroup.mk (b.constr ℝ f)
  have hq : Continuous q := QuotientAddGroup.continuous_mk.comp (constr_continuous b)
  have hv : 0 < 2 * π := by positivity
  have him : q '' Set.Icc 0 (fun _ : Fin n => 2 * π) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    obtain ⟨l, rfl⟩ := QuotientAddGroup.mk_surjective t
    let f := fun i => Int.fract (l (b i) / (2 * π)) * (2 * π)
    refine ⟨f, ⟨fun i => mul_nonneg (Int.fract_nonneg _) hv.le, fun i => ?_⟩, ?_⟩
    · exact mul_le_of_le_one_left hv.le (Int.fract_lt_one _).le
    · apply Eq.symm
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      apply period_on_span
      intro i
      refine ⟨⌊l (b i) / (2 * π)⌋, ?_⟩
      rw [LinearMap.sub_apply, Module.Basis.constr_basis]
      dsimp only [f, Int.fract]
      rw [sub_mul, div_mul_cancel₀ _ hv.ne', sub_sub_cancel]
  exact ⟨him ▸ isCompact_Icc.image hq⟩

/-- Any representative gives the same exponential at a lattice vector. -/
theorem phase_mk (x : Λ) (l : V →ₗ[ℝ] ℝ) :
    phase x (QuotientAddGroup.mk l) = exp ((l x : ℝ) * I) := by
  let t : RealTorus Λ := QuotientAddGroup.mk l
  have he : (QuotientAddGroup.mk t.out : RealTorus Λ) = QuotientAddGroup.mk l := Quotient.out_eq t
  obtain ⟨n, hn⟩ := (QuotientAddGroup.eq_iff_sub_mem.mp he : t.out - l ∈ periods Λ) x
  rw [LinearMap.sub_apply] at hn
  change exp ((t.out x : ℝ) * I) = _
  rw [exp_eq_exp_iff_exp_sub_eq_one, ← sub_mul, ← ofReal_sub, hn]
  push_cast
  rw [mul_assoc]
  exact exp_int_mul_two_pi_mul_I _

/-- The phase is continuous for the quotient topology. -/
theorem phase_continuous (x : Λ) : Continuous (phase x) := by
  apply (QuotientAddGroup.isQuotientMap_mk (periods Λ)).continuous_iff.mpr
  simp only [Function.comp_def, phase_mk]
  exact ((continuous_ofReal.comp (eval_continuous (x : V))).mul continuous_const).cexp

/-- Addition on the torus becomes multiplication of phases. -/
theorem phase_add (x : Λ) (s t : RealTorus Λ) : phase x (s + t) = phase x s * phase x t := by
  obtain ⟨l, rfl⟩ := QuotientAddGroup.mk_surjective s
  obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective t
  change phase x (QuotientAddGroup.mk (l + m)) = _
  rw [phase_mk, phase_mk, phase_mk, LinearMap.add_apply, ofReal_add, add_mul, exp_add]

private theorem phase_neg_one (h : FullLattice Λ) {x : Λ} (hx : x ≠ 0) :
    ∃ t : RealTorus Λ, phase x t = -1 := by
  obtain ⟨n, b, _⟩ := h
  have hcoord : ∃ i, b.equivFun (x : V) i ≠ 0 := by
    by_contra! he
    apply hx
    apply Subtype.ext
    apply b.equivFun.injective
    change b.equivFun (x : V) = b.equivFun 0
    rw [map_zero]
    exact funext he
  obtain ⟨i, hi⟩ := hcoord
  let l : V →ₗ[ℝ] ℝ := (π / b.equivFun (x : V) i) • b.coord i
  have hl : l x = π := div_mul_cancel₀ _ hi
  exact ⟨QuotientAddGroup.mk l, by rw [phase_mk, hl, exp_pi_mul_I]⟩

/-- The Haar average of a lattice character detects the zero vector. -/
theorem integral_phase (h : FullLattice Λ) (σ : Measure (RealTorus Λ))
    [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ] (x : Λ) :
    (∫ t, phase x t ∂σ) = if x = 0 then 1 else 0 := by
  split_ifs with hx
  · subst x
    simp [phase]
  · obtain ⟨u, hu⟩ := phase_neg_one h hx
    have he := integral_add_left_eq_self (μ := σ) (phase x) u
    simp only [phase_add, hu, neg_one_mul, integral_neg] at he
    exact neg_eq_self.mp he

/-- The real dual torus with its Haar probability measure and character integrals. -/
theorem spectralMeasure : SpectralMeasureStatement.{u} := by
  intro V _ _ Λ h
  have hcompact := h.compact
  have hclosed := periods_closed Λ
  refine ⟨inferInstance, inferInstance, ?_, fun x =>
    ⟨phase_continuous x, phase_mk x, phase_add x⟩, fun σ _ _ => integral_phase h σ⟩
  let K : PositiveCompacts (RealTorus Λ) := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let σ := Measure.addHaarMeasure K
  have hσ : IsProbabilityMeasure σ := ⟨Measure.addHaarMeasure_self (K₀ := K)⟩
  refine ⟨σ, ⟨inferInstance, hσ⟩, ?_⟩
  rintro τ ⟨hτ, hp⟩
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure τ σ

end Langlands.Stabilization.Local.Spectral
