import Langlands.Covering.KazhdanPatterson.KPTraceSpinPolar
import Langlands.Global.SplitCoverLeftCosetProjection

/-! # The polar spin coefficient of a real spherical test function -/

noncomputable section
set_option maxHeartbeats 600000
namespace Langlands.KazhdanPatterson.RealSpinCover
open Matrix Langlands.Archimedean Langlands.QuadraticForm.CliffordSpinLift
open scoped CompactlySupported

variable {m : ℕ} {G : Type*} [Group G] [TopologicalSpace G] (C : RealSpinCover m G)
local notation "Spin" => (RealCliffordSpin m)
local notation "πₛ" => (realCliffordSpinProjection m)
local notation "τ" => (realSpinTrace m)
local notation "Q" => (realSpinForm m)
local notation "GL" => (Langlands.GeneralLinear m ℝ)
local notation "K" => (unitaryCompact ℝ m)

/-- The trace of the spin polar factor, extended by zero to negative determinant. -/
def coefficient : G → ℝ := (C.positive : Set G).indicator (τ ∘ C.spin)

theorem coefficient_of_mem {g : G} (h : g ∈ C.positive) : C.coefficient g = τ (C.spin g) :=
  Set.indicator_of_mem h _

theorem coefficient_of_notMem {g : G} (h : g ∉ C.positive) : C.coefficient g = 0 :=
  Set.indicator_of_notMem h _

theorem kernel_eq : C.proj.ker = (C.j.comp (realCliffordSpinScalar m)).range := by
  ext g
  constructor
  · intro hg
    obtain ⟨s,rfl⟩ := C.kernel hg
    have hs : s ∈ (πₛ).ker := by
      apply Subtype.ext
      rw [← C.proj_j, MonoidHom.mem_ker.mp hg]
      rfl
    rw [← range_realCliffordSpinScalar] at hs
    obtain ⟨a,rfl⟩ := hs
    exact ⟨a,rfl⟩
  · rintro ⟨a,rfl⟩
    have ha : realCliffordSpinScalar m a ∈ (πₛ).ker := by
      rw [← range_realCliffordSpinScalar]; exact ⟨a,rfl⟩
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    apply Units.ext
    rw [C.proj_j, MonoidHom.mem_ker.mp ha]
    rfl

variable [IsTopologicalGroup G]

theorem proper_proj : IsProperMap C.proj := by
  apply Global.isProperMap_groupHom_of_finiteKernel C.continuous_proj C.covering.isOpenMap C.surjective
  rw [C.kernel_eq]
  exact Set.finite_range _

theorem continuous_coefficient [T2Space G] : Continuous C.coefficient := by
  have ho : IsClopen (C.positive : Set G) :=
    ⟨C.positive.isClosed_of_isOpen C.isOpen_positive,C.isOpen_positive⟩
  apply continuous_indicator (by simp [ho])
  rw [ho.1.closure_eq, continuousOn_iff_continuous_domRestrict]
  exact (continuous_realSpinTrace m).comp (C.continuous_spin_comp continuous_subtype_val (fun x => x.property))

theorem coefficient_rotate (s : Spin) (g : G) : C.coefficient (C.j s * g) = C.coefficient (g * C.j s) := by
  by_cases h : g ∈ C.positive
  · have hl := C.spin_mul h s 1
    have hr := C.spin_mul h 1 s
    simp only [map_one, mul_one, one_mul] at hl hr
    rw [C.coefficient_of_mem (C.positive.mul_mem (C.j_mem_positive s) h),
      C.coefficient_of_mem (C.positive.mul_mem h (C.j_mem_positive s)), hl, hr, realSpinTrace_mul_comm]
  · rw [C.coefficient_of_notMem (mt (C.positive.mul_mem_cancel_left (C.j_mem_positive s)).mp h),
      C.coefficient_of_notMem (mt (C.positive.mul_mem_cancel_right (C.j_mem_positive s)).mp h)]

private theorem reflection_orthogonal (i : Fin m) :
    (realReflectionGL i).valᵀ * (realReflectionGL i).val = 1 := by
  change (realSpinReflection i)ᵀ * realSpinReflection i = 1
  rw [show (realSpinReflection i)ᵀ = realSpinReflection i from diagonal_transpose _,realSpinReflection_sq]

theorem coefficient_reflect (i : Fin m) (d : G) (hd : C.proj d = realReflectionGL i) (g : G) :
    C.coefficient (d*g) = C.coefficient (g*d) := by
  have hiff : d*g ∈ C.positive ↔ g*d ∈ C.positive := by
    rw [mem_positive, mem_positive, map_mul, map_mul, Units.val_mul, Units.val_mul, det_mul,
      det_mul, mul_comm]
  by_cases h : g*d ∈ C.positive
  · obtain ⟨s,hs,hu⟩ := RealTriangularLift.spin_conjugation C.covering C.central C.continuous_j C.proj_j
      i d hd (C.spin (g*d))
    have hd' : (C.proj d).valᵀ * (C.proj d).val = 1 := by rw [hd]; exact reflection_orthogonal _
    have h₁ : (C.proj 1).valᵀ * (C.proj 1).val = 1 := by simp
    have hl := C.polarLift_orthogonal_mul C.covering d (g*d) 1 hd' h₁
    have hr := C.polarLift_orthogonal_mul C.covering 1 (d*g) d h₁ hd'
    simp only [mul_one,one_mul,mul_assoc] at hl hr
    have he : C.spin (d*g) = s := by
      apply C.injective_j
      apply mul_right_cancel (b := d)
      rw [C.j_spin (hiff.mpr h), ← hs, C.j_spin h, ← hl, hr]
    rw [C.coefficient_of_mem (hiff.mpr h), C.coefficient_of_mem h, he, realSpinTrace, realSpinTrace, hu]
    have hc := realCliffordScalar_reflect_coord m i ∅ (unit Q (C.spin (g*d)))
    rw [involute_unit] at hc
    simp only [Finset.notMem_empty, ite_false, one_mul] at hc
    exact hc
  · rw [C.coefficient_of_notMem (mt hiff.mp h), C.coefficient_of_notMem h]

theorem coefficient_scalar (a : rootsOfUnity 2 ℝ) (g : G) :
    C.coefficient (C.j (realCliffordSpinScalar m a) * g) =
      ((a : ℝˣ) : ℝ) * C.coefficient g := by
  by_cases h : g ∈ C.positive
  · have hl := C.spin_mul h (realCliffordSpinScalar m a) 1
    simp only [map_one, mul_one] at hl
    rw [C.coefficient_of_mem (C.positive.mul_mem (C.j_mem_positive _) h), C.coefficient_of_mem h, hl,
      realSpinTrace, realSpinTrace, map_mul, Units.val_mul, realCliffordSpinScalar, unit_scalar,
      ← Algebra.smul_def, map_smul, smul_eq_mul]
  · rw [C.coefficient_of_notMem (mt (C.positive.mul_mem_cancel_left (C.j_mem_positive _)).mp h),
      C.coefficient_of_notMem h, mul_zero]

variable [T2Space G]

/-- Multiply the pullback of a compactly supported function by the polar spin coefficient. -/
def test (F : C_c(GL, ℂ)) : C_c(G, ℂ) where
  toFun g := C.coefficient g • F (C.proj g)
  continuous_toFun := C.continuous_coefficient.smul (F.continuous.comp C.continuous_proj)
  hasCompactSupport' := by
    apply HasCompactSupport.of_support_subset_isCompact
      (C.proper_proj.isCompact_preimage F.hasCompactSupport.isCompact)
    intro g hg
    apply subset_tsupport F
    intro h
    exact hg (by change C.coefficient g • F (C.proj g) = 0; rw [h, smul_zero])

theorem test_apply (F : C_c(GL, ℂ)) (g : G) : C.test F g = C.coefficient g • F (C.proj g) := rfl

theorem test_of_notMem (F : C_c(GL, ℂ)) (g : G) (hg : g ∉ C.positive) : C.test F g = 0 := by
  rw [test_apply, coefficient_of_notMem _ hg, zero_smul]

theorem test_scalar (F : C_c(GL, ℂ)) (a : rootsOfUnity 2 ℝ) (g : G) :
    C.test F (C.j (realCliffordSpinScalar m a) * g) = ((a : ℝˣ) : ℝ) • C.test F g := by
  have ha : C.j (realCliffordSpinScalar m a) ∈ C.proj.ker := by
    rw [C.kernel_eq]
    exact ⟨a,rfl⟩
  rw [test_apply, test_apply, coefficient_scalar, map_mul, MonoidHom.mem_ker.mp ha, one_mul, mul_smul]

theorem isSpinRadial_test (F : C_c(GL, ℂ))
    (hl : ∀ k : K, ∀ g, F (k.val * g) = F g) (hr : ∀ k : K, ∀ g, F (g * k.val) = F g) :
    C.IsSpinRadial C.j (C.test F) := by
  have hj (s : Spin) : C.proj (C.j s) ∈ K := (mem_orthogonalGroup_iff' _ _).mpr (C.j_orthogonal s)
  constructor
  · intro g
    by_cases hg : g ∈ C.positive
    · have he (s : Spin) : C.test F (C.j s * g) = τ (s * C.spin g) • F (C.proj g) := by
        have h := C.spin_mul hg s 1
        simp only [map_one, mul_one] at h
        rw [test_apply, coefficient_of_mem _ (C.positive.mul_mem (C.j_mem_positive s) hg), h,
          map_mul, hl ⟨_,hj s⟩]
      simp_rw [he]
      exact IsSpinCoefficient.of_trace _ _
    · have he (s : Spin) : C.test F (C.j s * g) = 0 :=
        C.test_of_notMem _ _ (mt (C.positive.mul_mem_cancel_left (C.j_mem_positive s)).mp hg)
      intro s
      simp only [he,smul_zero,Finset.sum_const_zero]
  · intro s g
    rw [test_apply, test_apply, coefficient_rotate, map_mul C.proj, map_mul C.proj, hl ⟨_,hj s⟩, hr ⟨_,hj s⟩]
  · intro i d hd g
    have h : C.proj d ∈ K := by
      rw [hd]
      exact (mem_orthogonalGroup_iff' _ _).mpr (reflection_orthogonal i)
    rw [test_apply, test_apply, C.coefficient_reflect i d hd, map_mul C.proj, map_mul C.proj, hl ⟨_,h⟩, hr ⟨_,h⟩]

end Langlands.KazhdanPatterson.RealSpinCover
