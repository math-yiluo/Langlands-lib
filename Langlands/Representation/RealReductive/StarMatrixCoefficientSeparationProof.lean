import Langlands.Representation.RealReductive.StarMatrixCoefficientSeparationStatement
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Proof of separation by adjoint-compatible matrix coefficients -/

noncomputable section

namespace Langlands.RealReductive

open Function MeasureTheory Set Matrix
open scoped Kronecker

set_option autoImplicit false

universe v w

variable {G : Type v} [Group G] [TopologicalSpace G]

private def coefficient {S : Set G} {ι : Type w} [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix ι ι ℂ) (hρ : Continuous ρ) (i j : ι) : C(S, ℂ) :=
  ⟨fun x => ρ x.val i j, (hρ.matrix_elem i j).comp continuous_subtype_val⟩

private def coefficients (S : Set G) (adj : G → G) : Set C(S, ℂ) :=
  {f | ∃ (ι : Type w) (hFin : Fintype ι) (hEq : DecidableEq ι),
    letI := hFin
    letI := hEq
    ∃ (ρ : G →* Matrix ι ι ℂ) (hρ : Continuous ρ),
      (∀ g, ρ (adj g) = star (ρ g)) ∧ ∃ i j, f = coefficient ρ hρ i j}

private theorem one_mem_coefficients (S : Set G) (adj : G → G) :
    (1 : C(S, ℂ)) ∈ coefficients.{v, w} S adj := by
  let i : ULift.{w} Unit := ⟨()⟩
  refine ⟨ULift.{w} Unit, inferInstance, inferInstance, 1, continuous_const,
    fun g => (star_one _).symm, i, i, ?_⟩
  ext x
  simp [coefficient]

private theorem mul_mem_coefficients {S : Set G} {adj : G → G} {f h : C(S, ℂ)}
    (hf : f ∈ coefficients.{v, w} S adj) (hh : h ∈ coefficients.{v, w} S adj) :
    f * h ∈ coefficients.{v, w} S adj := by
  obtain ⟨ι, _, _, ρ, hρ, hρadj, i, j, rfl⟩ := hf
  obtain ⟨κ, _, _, τ, hτ, hτadj, k, l, rfl⟩ := hh
  let σ : G →* Matrix (ι × κ) (ι × κ) ℂ :=
    { toFun := fun g => ρ g ⊗ₖ τ g
      map_one' := by simp
      map_mul' := fun g h => by simp only [map_mul, mul_kronecker_mul] }
  have hσ : Continuous σ := continuous_matrix fun a b =>
    (hρ.matrix_elem a.1 b.1).mul (hτ.matrix_elem a.2 b.2)
  have hσadj (g : G) : σ (adj g) = star (σ g) := by
    change ρ (adj g) ⊗ₖ τ (adj g) = (ρ g ⊗ₖ τ g)ᴴ
    rw [hρadj, hτadj, conjTranspose_kronecker]
    rfl
  exact ⟨ι × κ, inferInstance, inferInstance, σ, hσ, hσadj, (i, k), (j, l), rfl⟩

private theorem star_mem_coefficients {S : Set G} {adj : G → G} {f : C(S, ℂ)}
    (hf : f ∈ coefficients.{v, w} S adj) : star f ∈ coefficients.{v, w} S adj := by
  obtain ⟨ι, _, _, ρ, hρ, hρadj, i, j, rfl⟩ := hf
  let σ : G →* Matrix ι ι ℂ := (starRingEnd ℂ).mapMatrix.toMonoidHom.comp ρ
  have hσ : Continuous σ := continuous_matrix fun a b =>
    (Complex.continuous_conj.comp (hρ.matrix_elem a b))
  have hσadj (g : G) : σ (adj g) = star (σ g) := by
    ext a b
    change star (ρ (adj g) a b) = star (star (ρ g b a))
    rw [hρadj]
    rfl
  exact ⟨ι, inferInstance, inferInstance, σ, hσ, hσadj, i, j, rfl⟩

private def coefficientAlgebra (S : Set G) (adj : G → G) : StarSubalgebra ℂ C(S, ℂ) where
  carrier := Submodule.span ℂ (coefficients.{v, w} S adj)
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  one_mem' := Submodule.subset_span (one_mem_coefficients S adj)
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span (one_mem_coefficients S adj))
  mul_mem' := by
    intro f h hf hh
    let M := Submodule.span ℂ (coefficients.{v, w} S adj)
    apply Submodule.span_induction₂ (p := fun x y _ _ => x * y ∈ M) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hh
    · intro _ _ hx hy
      exact Submodule.subset_span (mul_mem_coefficients hx hy)
    · intro y _
      rw [zero_mul]
      exact M.zero_mem
    · intro x _
      rw [mul_zero]
      exact M.zero_mem
    · intro x y z _ _ _ hx hy
      rw [add_mul]
      exact M.add_mem hx hy
    · intro x y z _ _ _ hy hz
      rw [mul_add]
      exact M.add_mem hy hz
    · intro c x y _ _ h
      rw [smul_mul_assoc]
      exact M.smul_mem c h
    · intro c x y _ _ h
      rw [mul_smul_comm]
      exact M.smul_mem c h
  star_mem' := by
    intro f hf
    let M := Submodule.span ℂ (coefficients.{v, w} S adj)
    apply Submodule.span_induction (p := fun h _ => star h ∈ M) ?_ ?_ ?_ ?_ hf
    · intro x hx
      exact Submodule.subset_span (star_mem_coefficients hx)
    · rw [star_zero]
      exact M.zero_mem
    · intro x y _ _ hx hy
      rw [star_add]
      exact M.add_mem hx hy
    · intro c x _ hx
      rw [star_smul]
      exact M.smul_mem (star c) hx

set_option maxHeartbeats 600000 in
/-- The coefficient algebra is dense on the support by Stone–Weierstrass. The integral pairing
with the conjugate of the function then gives almost-everywhere and pointwise vanishing. -/
theorem starMatrixCoefficientSeparation (G : Type v) [Group G] [TopologicalSpace G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] :
    StarMatrixCoefficientSeparationStatement.{v, w} G := by
  intro adj hFaithful μ hμ hPos f hf hCompact hVanishing
  let : IsFiniteMeasureOnCompacts μ := hμ
  let : μ.IsOpenPosMeasure := hPos
  obtain ⟨ι, _, _, ρ, hρ, hInj, hAdj⟩ := hFaithful
  let S := tsupport f
  let : CompactSpace S := isCompact_iff_compactSpace.mp hCompact
  have hS : MeasurableSet S := (isClosed_tsupport f).measurableSet
  let ν : Measure S := μ.comap Subtype.val
  have hν : ν univ = μ S := by
    have he := map_comap_subtype_coe (μ := μ) hS
    have hu := congrArg (fun m : Measure G => m univ) he
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter] at hu
    exact hu
  let : IsFiniteMeasure ν := ⟨hν ▸ hCompact.measure_lt_top⟩
  let F : C(S, ℂ) := ⟨fun x => f x.val, hf.comp continuous_subtype_val⟩
  have hIntegrable (p : C(S, ℂ)) : Integrable (fun x : S => F x * p x) ν :=
    (F.continuous.mul p.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let L : C(S, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun p => ∫ x : S, F x * p x ∂ν
      map_add' := fun p q => by
        change (∫ x : S, F x * (p x + q x) ∂ν) = _
        simp only [mul_add]
        exact integral_add (hIntegrable p) (hIntegrable q)
      map_smul' := fun c p => by
        change (∫ x : S, F x * (c * p x) ∂ν) = c * ∫ x : S, F x * p x ∂ν
        simp_rw [mul_left_comm (F _) c, integral_const_mul] }
  have hL : Continuous L := by
    refine (L.mkContinuous (‖F‖ * ν.real univ) (fun p => ?_)).continuous
    change ‖∫ x : S, F x * p x ∂ν‖ ≤ _
    rw [mul_right_comm]
    apply norm_integral_le_of_norm_le_const
    exact ae_of_all _ fun x => (norm_mul_le _ _).trans
      (mul_le_mul (F.norm_coe_le_norm x) (p.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _))
  have hIntegral (b : G → ℂ) : (∫ x : S, f x.val * b x.val ∂ν) = ∫ g, f g * b g ∂μ := by
    refine (integral_subtype_comap hS (μ := μ) (fun g => f g * b g)).trans ?_
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro g hg
    rw [image_eq_zero_of_notMem_tsupport hg, zero_mul]
  let A := coefficientAlgebra.{v, w} S adj
  have hSep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, j, hij⟩ : ∃ i j, ρ x.val i j ≠ ρ y.val i j := by
      by_contra! h
      exact hxy (Subtype.ext (hInj (Matrix.ext h)))
    refine ⟨coefficient ρ hρ i j, ⟨_, ?_, rfl⟩, hij⟩
    exact Submodule.subset_span ⟨ι, inferInstance, inferInstance, ρ, hρ, hAdj, i, j, rfl⟩
  have hSpan : Submodule.span ℂ (coefficients.{v, w} S adj) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨κ, _, _, τ, hτ, hτadj, k, l, rfl⟩
    change (∫ x : S, f x.val * τ x.val k l ∂ν) = 0
    exact (hIntegral (fun g => τ g k l)).trans (hVanishing κ τ hτ hτadj k l)
  have hTop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hSep
  have hZero : closure (A : Set C(S, ℂ)) ⊆ {p | L p = 0} :=
    closure_minimal (fun _ hp => hSpan hp) (isClosed_eq hL continuous_const)
  have hStar : star F ∈ closure (A : Set C(S, ℂ)) := by
    change star F ∈ A.topologicalClosure
    rw [hTop]
    trivial
  have hi : (∫ g, f g * star (f g) ∂μ) = 0 := (hIntegral (fun g => star (f g))).symm.trans
    (hZero hStar)
  have hNormSq : (∫ g, ‖f g‖ ^ 2 ∂μ) = 0 := by
    have he : (∫ g, f g * star (f g) ∂μ) = (↑(∫ g, ‖f g‖ ^ 2 ∂μ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (ae_of_all _ fun g =>
        (Complex.mul_conj' (f g)).trans (Complex.ofReal_pow _ _).symm)
    exact_mod_cast he.symm.trans hi
  have hNormComp : HasCompactSupport (fun g => ‖f g‖ ^ 2) :=
    HasCompactSupport.intro hCompact (fun g hg => by simp [image_eq_zero_of_notMem_tsupport hg])
  have hNormInt := (hf.norm.pow 2).integrable_of_hasCompactSupport hNormComp (μ := μ)
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hNormInt).mp hNormSq
  apply (hf.ae_eq_iff_eq μ continuous_const).mp
  filter_upwards [hae] with g hg
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hg)

end Langlands.RealReductive
