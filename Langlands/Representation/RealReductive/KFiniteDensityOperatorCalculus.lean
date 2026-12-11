import Langlands.Representation.RealReductive.KFiniteDistributionAlgebra
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth
import Langlands.Geometry.Manifold.SmoothGroupConjugation

/-!
# Calculus of the operators `h dk` and `X ∈ 𝔤_ℂ` on `C_c^∞(G)`

For a real reductive group `G` with maximal compact subgroup `K`, this file collects identities
between the operators by which `R(𝔤, K)` acts on `C_c^∞(G)` (`densityOperator`,
`envelopingTestAction`) and right translation:

* `R_g X = Ad(g) X R_g` for `X ∈ 𝔤_ℂ` and the transport of `X` and of `h dk` by a smooth
  automorphism `σ` preserving `K` (`σ_* X = D_ℂ X` when `σ (exp X) = exp (D X)`, and
  `σ_* (h dk) = (h ∘ σ⁻¹) dk`, since `σ` preserves the Haar probability measure of `K`);
* for a continuous representation `E` of `K` on `ℂ^ι`, the matrix `P_K = (E(k)_{αβ} dk)` of the
  `K`-average on `ι → C_c^∞(G)`: `E(k) R_k P_K = P_K`, `P_K² = P_K`, `P_K X P_K = X P_K` for
  `K`-equivariant `X`, and `(Z + E'(Z)) P_K = 0` for `Z ∈ 𝔨`;
* scalar, trace and transport rules for `P_K`, and the membership of the entries of `M P_K` in
  `R(𝔤, K)` when the entries of `M` come from `U(𝔤_ℂ)`.
-/

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Analysis Langlands.LinearLieGroup MeasureTheory Langlands.Geometry.Manifold
open scoped Manifold ContDiff TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

section Smooth

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)

private local instance : FiniteDimensional ℝ (GroupLieAlgebra I G) :=
  inferInstanceAs (FiniteDimensional ℝ R.lieAlgebra)

/-- **Right translation** `f ↦ (x ↦ f (x g))` on `C_c^∞(G)`. -/
def rightTranslateTest (g : G) : Module.End ℂ R.smoothTestFunctions where
  toFun f := ⟨fun x => (f : G → ℂ) (x * g),
    R.comp_mem_smoothTestFunctions f.2 (Homeomorph.mulRight g) contMDiff_mul_right⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem rightTranslateTest_apply (g : G) (f : R.smoothTestFunctions) (x : G) :
    (R.rightTranslateTest g f : G → ℂ) x = (f : G → ℂ) (x * g) :=
  rfl

/-- `c ⊗ X ∈ 𝔤_ℂ` acts on `C_c^∞(G)` by `c` times the invariant derivative along `X`. -/
theorem envelopingTestAction_ι_tmul_apply (c : ℂ) (X : R.lieAlgebra) (f : R.smoothTestFunctions)
    (x : G) :
    (R.envelopingTestAction (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) f : G → ℂ) x =
      c • groupDirectionalValue I (R.expChartLieEquiv X) f x := by
  have h3 : UniversalEnvelopingAlgebra.lift ℂ
      ((UniversalEnvelopingAlgebra.ι ℂ).comp R.complexChartLieHom)
        (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) =
      UniversalEnvelopingAlgebra.ι ℂ
        (L := Langlands.Archimedean.ComplexGroupLieAlgebra I G)
        (c ⊗ₜ[ℝ] R.expChartLieEquiv X) := by
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  have h2 := Langlands.Archimedean.rightRegularTestEnvelopingAction_ι_tmul
    (E := R.lieAlgebra) (G := G) c (R.expChartLieEquiv X) f x
  rw [← h3] at h2
  exact h2

/-- The invariant derivative of a smooth function along `X` is the derivative of
`s ↦ f (g exp (s X))` at `0`. -/
theorem hasDerivAt_mul_exp_groupDirectionalValue {f : G → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f)
    (X : R.lieAlgebra) (g : G) :
    HasDerivAt (fun s : ℝ => f (g * R.exp (s • X)))
      (groupDirectionalValue I (R.expChartLieEquiv X) f g) 0 := by
  have hφ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y : G => f (g * y)) :=
    hf.comp (contMDiff_const.mul contMDiff_id)
  have hm : HasMFDerivAt I 𝓘(ℝ, ℂ) (fun y : G => f (g * y)) 1
      (mfderiv I 𝓘(ℝ, ℂ) (fun y : G => f (g * y)) 1) :=
    (hφ.mdifferentiableAt (by simp)).hasMFDerivAt
  have e2 : writtenInExtChartAt I 𝓘(ℝ, ℂ) (1 : G) (fun y : G => f (g * y)) =
      fun Y : R.lieAlgebra => f (g * R.exp Y) := by
    funext Y
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.comp_apply, id, R.extChartAt_symm_apply, one_mul]
  have hF := hm.2
  rw [e2, R.extChartAt_self, modelWithCornersSelf_coe, Set.range_id,
    hasFDerivWithinAt_univ] at hF
  have hF' : HasFDerivAt (fun Y : R.lieAlgebra => f (g * R.exp Y))
      (mfderiv I 𝓘(ℝ, ℂ) (fun y : G => f (g * y)) 1) ((0 : ℝ) • X) := by
    rw [zero_smul]; exact hF
  have h2 := hF'.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const X)
  rw [one_smul] at h2
  unfold groupDirectionalValue mvfderiv
  exact h2

/-- **Right translation and right-invariant differentiation**: `R_g ∘ X = Ad(g) X ∘ R_g`. -/
theorem rightTranslateTest_mul_envelopingTestAction_ι (g : G) (X : R.complexLieAlgebra) :
    R.rightTranslateTest g * R.envelopingTestAction (UniversalEnvelopingAlgebra.ι ℂ X) =
      R.envelopingTestAction (UniversalEnvelopingAlgebra.ι ℂ (R.complexAdjoint g X)) *
        R.rightTranslateTest g := by
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY => simp only [map_add, mul_add, add_mul, hX, hY]
  | tmul c Y =>
    refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
    rw [complexAdjoint_tmul]
    change (R.envelopingTestAction (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] Y)) f : G → ℂ)
        (x * g) = (R.envelopingTestAction (UniversalEnvelopingAlgebra.ι ℂ
          (c ⊗ₜ[ℝ] R.adjoint g Y)) (R.rightTranslateTest g f) : G → ℂ) x
    rw [R.envelopingTestAction_ι_tmul_apply, R.envelopingTestAction_ι_tmul_apply,
      groupDirectionalValue_rightTranslation I g _ f.2.1 x]
    congr 2
    exact R.groupTangentConjugation_eq_adjoint g Y

/-- **Transport of right-invariant differentiation**: if `σ (exp X) = exp (D X)`, then
`σ_*` sends the operator of `c ⊗ X` to the operator of `c ⊗ D X`. -/
theorem transport_envelopingTestAction_ι_tmul (σ : R.SmoothKAutomorphism)
    (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) (hD : ∀ X, σ.toMulEquiv (R.exp X) = R.exp (D X))
    (c : ℂ) (X : R.lieAlgebra) :
    σ.transport (R.envelopingTestAction (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X))) =
      R.envelopingTestAction (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] D X)) := by
  refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
  rw [SmoothKAutomorphism.transport_apply_apply, R.envelopingTestAction_ι_tmul_apply,
    R.envelopingTestAction_ι_tmul_apply]
  congr 1
  have h1 := R.hasDerivAt_mul_exp_groupDirectionalValue (σ.pullback f).2.1 X
    (σ.toMulEquiv.symm x)
  have h2 := R.hasDerivAt_mul_exp_groupDirectionalValue f.2.1 (D X) x
  refine h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
  change (f : G → ℂ) (σ.toMulEquiv (σ.toMulEquiv.symm x * R.exp (s • X))) =
    (f : G → ℂ) (x * R.exp (s • D X))
  rw [map_mul, MulEquiv.apply_symm_apply, hD, map_smul]

section KAverage

attribute [local instance] maximalCompactMeasurableSpace maximalCompactBorelSpace

open Classical in
/-- Extension by zero of a function on `K` to `G`. -/
def kExtend (e : R.maximalCompact → ℂ) : G → ℂ :=
  fun g => if hg : g ∈ R.maximalCompact then e ⟨g, hg⟩ else 0

@[simp] theorem kExtend_coe (e : R.maximalCompact → ℂ) (k : R.maximalCompact) :
    R.kExtend e k = e k := by
  simp [kExtend]

theorem continuous_kExtend {e : R.maximalCompact → ℂ} (he : Continuous e) :
    Continuous (fun k : R.maximalCompact => R.kExtend e k) := by
  simpa using he

theorem densityOperator_kExtend_apply {e : R.maximalCompact → ℂ} (he : Continuous e)
    (f : R.smoothTestFunctions) (x : G) :
    (R.densityOperator (R.kExtend e) f : G → ℂ) x =
      ∫ k, e k * (f : G → ℂ) (x * k) ∂R.maximalCompactHaar := by
  rw [R.densityOperator_apply (R.continuous_kExtend he)]
  simp

theorem integrable_mul_test {e : R.maximalCompact → ℂ} (he : Continuous e)
    (f : R.smoothTestFunctions) (x : G) :
    Integrable (fun k : R.maximalCompact => e k * (f : G → ℂ) (x * k)) R.maximalCompactHaar :=
  (he.mul (f.2.1.continuous.comp (continuous_const.mul continuous_subtype_val))
    ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Linearity of `h ↦ h dk`** for finite sums of densities continuous on `K`. -/
theorem densityOperator_sum {ν : Type*} (s : Finset ν) (h : ν → G → ℂ)
    (hc : ∀ i ∈ s, Continuous fun k : R.maximalCompact => h i k) :
    R.densityOperator (∑ i ∈ s, h i) = ∑ i ∈ s, R.densityOperator (h i) := by
  have hc' : Continuous fun k : R.maximalCompact => (∑ i ∈ s, h i) (k : G) := by
    simp only [Finset.sum_apply]
    exact continuous_finsetSum _ hc
  refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
  rw [R.densityOperator_apply hc', LinearMap.sum_apply]
  simp only [Finset.sum_apply, Finset.sum_mul, Submodule.coe_sum]
  rw [integral_finsetSum _ (fun i hi => R.integrable_mul_test (hc i hi) f x)]
  exact Finset.sum_congr rfl fun i hi => (R.densityOperator_apply (hc i hi) f x).symm

/-- **Homogeneity of `h ↦ h dk`** for densities continuous on `K`. -/
theorem densityOperator_smul (c : ℂ) {h : G → ℂ}
    (hc : Continuous fun k : R.maximalCompact => h k) :
    R.densityOperator (c • h) = c • R.densityOperator h := by
  have hc' : Continuous fun k : R.maximalCompact => (c • h) (k : G) :=
    continuous_const.mul hc
  refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
  rw [R.densityOperator_apply hc', LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply,
    R.densityOperator_apply hc, smul_eq_mul, ← integral_const_mul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- `h dk` depends only on the values of `h` on `K`. -/
theorem densityOperator_congr {h₁ h₂ : G → ℂ}
    (heq : ∀ k : R.maximalCompact, h₁ k = h₂ k) :
    R.densityOperator h₁ = R.densityOperator h₂ := by
  have : (fun k : R.maximalCompact => h₁ k) = fun k : R.maximalCompact => h₂ k := funext heq
  by_cases hc : Continuous fun k : R.maximalCompact => h₁ k
  · have hc2 : Continuous fun k : R.maximalCompact => h₂ k := this ▸ hc
    rw [densityOperator, densityOperator, dite_eq_left hc, dite_eq_left hc2]
    congr 1
    exact ContinuousMap.ext heq
  · have hc2 : ¬ Continuous fun k : R.maximalCompact => h₂ k := this ▸ hc
    rw [densityOperator, densityOperator, dite_eq_right hc, dite_eq_right hc2]

namespace SmoothKAutomorphism

variable {R}

theorem apply_mem_maximalCompact_iff (σ : R.SmoothKAutomorphism) (g : G) :
    σ.toMulEquiv g ∈ R.maximalCompact ↔ g ∈ R.maximalCompact := by
  conv_lhs => rw [← σ.map_maximalCompact]
  rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]

/-- **The restriction of `σ` to `K`**, a homeomorphic automorphism of `K`. -/
def kRestrict (σ : R.SmoothKAutomorphism) : R.maximalCompact ≃ₜ* R.maximalCompact where
  toFun k := ⟨σ.toMulEquiv k, (σ.apply_mem_maximalCompact_iff k).2 k.2⟩
  invFun k := ⟨σ.toMulEquiv.symm k, (σ.apply_mem_maximalCompact_iff _).1 (by simp)⟩
  left_inv k := Subtype.ext (by simp)
  right_inv k := Subtype.ext (by simp)
  map_mul' k k' := Subtype.ext (by simp)
  continuous_toFun := (σ.toHomeomorph.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (σ.toHomeomorph.symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem coe_kRestrict_apply (σ : R.SmoothKAutomorphism) (k : R.maximalCompact) :
    (σ.kRestrict k : G) = σ.toMulEquiv k :=
  rfl

@[simp] theorem coe_kRestrict_symm_apply (σ : R.SmoothKAutomorphism) (k : R.maximalCompact) :
    (σ.kRestrict.symm k : G) = σ.toMulEquiv.symm k :=
  rfl

/-- **`σ` preserves the Haar measure of `K`** (uniqueness of the Haar probability measure). -/
theorem measurePreserving_kRestrict (σ : R.SmoothKAutomorphism) :
    MeasurePreserving σ.kRestrict R.maximalCompactHaar R.maximalCompactHaar := by
  refine ⟨σ.kRestrict.continuous.measurable, ?_⟩
  have : IsProbabilityMeasure (R.maximalCompactHaar.map σ.kRestrict) :=
    (Measure.isProbabilityMeasure_map_iff σ.kRestrict.continuous.measurable.aemeasurable).2
      inferInstance
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- **Transport of `h dk`**: `σ_*(h dk) = (h ∘ σ⁻¹) dk`. -/
theorem transport_densityOperator (σ : R.SmoothKAutomorphism) {h : G → ℂ}
    (hh : Continuous fun k : R.maximalCompact => h k) :
    σ.transport (R.densityOperator h) = R.densityOperator (h ∘ σ.toMulEquiv.symm) := by
  have hh' : Continuous fun k : R.maximalCompact => (h ∘ σ.toMulEquiv.symm) k :=
    hh.comp σ.kRestrict.symm.continuous
  refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
  rw [SmoothKAutomorphism.transport_apply_apply, R.densityOperator_apply hh,
    R.densityOperator_apply hh']
  refine Eq.trans ?_ (σ.measurePreserving_kRestrict.integral_comp
    σ.kRestrict.toHomeomorph.measurableEmbedding
    (fun k : R.maximalCompact => (h ∘ σ.toMulEquiv.symm) k * (f : G → ℂ) (x * k)))
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  change h k * (f : G → ℂ) (σ.toMulEquiv (σ.toMulEquiv.symm x * k)) =
    h (σ.toMulEquiv.symm (σ.toMulEquiv k)) * (f : G → ℂ) (x * σ.toMulEquiv k)
  rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply]

/-- **Transport of `X ∈ 𝔤_ℂ`**: `σ_* X = D_ℂ X` when `σ (exp X) = exp (D X)`. -/
theorem transport_envelopingTestAction_ι (σ : R.SmoothKAutomorphism)
    (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) (hD : ∀ X, σ.toMulEquiv (R.exp X) = R.exp (D X))
    (X : R.complexLieAlgebra) :
    σ.transport (R.envelopingTestAction (UniversalEnvelopingAlgebra.ι ℂ X)) =
      R.envelopingTestAction (UniversalEnvelopingAlgebra.ι ℂ (D.baseChange ℂ X)) := by
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY =>
    have hadd : ∀ a b : Module.End ℂ R.smoothTestFunctions,
        σ.transport (a + b) = σ.transport a + σ.transport b := fun a b => σ.transport.map_add' a b
    rw [map_add (UniversalEnvelopingAlgebra.ι ℂ), map_add R.envelopingTestAction, hadd, hX, hY,
      map_add (D.baseChange ℂ), map_add (UniversalEnvelopingAlgebra.ι ℂ),
      map_add R.envelopingTestAction]
  | tmul c Y =>
    rw [LinearMap.baseChange_tmul]
    exact R.transport_envelopingTestAction_ι_tmul σ D hD c Y

end SmoothKAutomorphism

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The matrix of the measures `E(k)_{αβ} dk`** for a representation `E` of `K` on `ℂ^ι`:
the operator of the `K`-average `F ↦ ∫_K E(k) F(· k) dk` on `ι → C_c^∞(G)`. -/
def kMatrixDensity (E : R.maximalCompact → Matrix ι ι ℂ) :
    Matrix ι ι (Module.End ℂ R.smoothTestFunctions) :=
  fun α β => R.densityOperator (R.kExtend fun k => E k α β)

/-- **The matrix `E(k) R_k`**: the action `F ↦ E(k) F(· k)` of `k ∈ K` on `ι → C_c^∞(G)`. -/
def kMatrixTranslate (E : R.maximalCompact →* Matrix ι ι ℂ) (k : R.maximalCompact) :
    Matrix ι ι (Module.End ℂ R.smoothTestFunctions) :=
  fun α β => E k α β • R.rightTranslateTest k

omit [DecidableEq ι] in
theorem matrix_mul_apply_apply (M N : Matrix ι ι (Module.End ℂ R.smoothTestFunctions)) (α γ : ι)
    (f : R.smoothTestFunctions) (x : G) :
    ((M * N) α γ f : G → ℂ) x = ∑ β, (M α β (N β γ f) : G → ℂ) x := by
  simp [Matrix.mul_apply, LinearMap.sum_apply, Finset.sum_apply]

theorem kMatrixTranslate_mul_apply_apply (E : R.maximalCompact →* Matrix ι ι ℂ)
    (k : R.maximalCompact) (N : Matrix ι ι (Module.End ℂ R.smoothTestFunctions)) (α γ : ι)
    (f : R.smoothTestFunctions) (x : G) :
    ((R.kMatrixTranslate E k * N) α γ f : G → ℂ) x =
      ∑ β, E k α β * (N β γ f : G → ℂ) (x * k) := by
  rw [matrix_mul_apply_apply]
  rfl

/-- **`K`-invariance of the `K`-average**: `E(k) R_k P_K = P_K` (left invariance of `dk`). -/
theorem kMatrixTranslate_mul_kMatrixDensity (E : R.maximalCompact →* Matrix ι ι ℂ)
    (hE : ∀ α β, Continuous fun k => E k α β) (k : R.maximalCompact) :
    R.kMatrixTranslate E k * R.kMatrixDensity E = R.kMatrixDensity E := by
  refine Matrix.ext fun α γ => LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
  rw [kMatrixTranslate_mul_apply_apply]
  simp only [kMatrixDensity, R.densityOperator_kExtend_apply (hE _ _)]
  rw [← integral_mul_left_eq_self _ k]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun β _ => (R.integrable_mul_test (hE β γ) f _).const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k' => ?_)
  simp only [map_mul, Matrix.mul_apply, Finset.sum_mul, Subgroup.coe_mul, mul_assoc]

/-- **The `K`-average fixes `K`-invariant vectors**: if `E(k) R_k M = M` for all `k`, then
`P_K M = M` (`dk` has mass one). -/
theorem kMatrixDensity_mul_of_forall (E : R.maximalCompact →* Matrix ι ι ℂ)
    (hE : ∀ α β, Continuous fun k => E k α β)
    (M : Matrix ι ι (Module.End ℂ R.smoothTestFunctions))
    (hM : ∀ k, R.kMatrixTranslate E k * M = M) :
    R.kMatrixDensity E * M = M := by
  refine Matrix.ext fun α γ => LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
  rw [matrix_mul_apply_apply]
  simp only [kMatrixDensity, R.densityOperator_kExtend_apply (hE _ _)]
  rw [← integral_finsetSum _ (fun β _ => R.integrable_mul_test (hE α β) _ x)]
  have h : ∀ k, ∑ β, E k α β * (M β γ f : G → ℂ) (x * k) = (M α γ f : G → ℂ) x := by
    intro k
    rw [← R.kMatrixTranslate_mul_apply_apply, hM k]
  simp only [h, integral_const, probReal_univ, one_smul]

/-- **The `K`-average is idempotent**: `P_K² = P_K`. -/
theorem kMatrixDensity_mul_self (E : R.maximalCompact →* Matrix ι ι ℂ)
    (hE : ∀ α β, Continuous fun k => E k α β) :
    R.kMatrixDensity E * R.kMatrixDensity E = R.kMatrixDensity E :=
  R.kMatrixDensity_mul_of_forall E hE _ (R.kMatrixTranslate_mul_kMatrixDensity E hE)

/-- **Equivariant operators preserve the `K`-invariants**: if `E(k) R_k X = X E(k) R_k` for all
`k`, then `P_K X P_K = X P_K`. -/
theorem kMatrixDensity_mul_mul_kMatrixDensity (E : R.maximalCompact →* Matrix ι ι ℂ)
    (hE : ∀ α β, Continuous fun k => E k α β)
    (X : Matrix ι ι (Module.End ℂ R.smoothTestFunctions))
    (hX : ∀ k, R.kMatrixTranslate E k * X = X * R.kMatrixTranslate E k) :
    R.kMatrixDensity E * (X * R.kMatrixDensity E) = X * R.kMatrixDensity E :=
  R.kMatrixDensity_mul_of_forall E hE _ fun k => by
    rw [← mul_assoc, hX, mul_assoc, R.kMatrixTranslate_mul_kMatrixDensity E hE]

/-- **Infinitesimal invariance of the `K`-average**: for `Z ∈ 𝔨` and `E'` the derivative of
`t ↦ E(exp t Z)` at `0`, `(Z + E') P_K = 0`. -/
theorem envelopingTestAction_add_mul_kMatrixDensity (E : R.maximalCompact →* Matrix ι ι ℂ)
    (hE : ∀ α β, Continuous fun k => E k α β) (Z : R.lieAlgebra)
    (hZ : ∀ t : ℝ, R.exp (t • Z) ∈ R.maximalCompact) (E' : Matrix ι ι ℂ)
    (hE' : ∀ α β, HasDerivAt (fun t : ℝ => E ⟨R.exp (t • Z), hZ t⟩ α β) (E' α β) 0) :
    (Matrix.diagonal (fun _ => R.envelopingTestAction
        (UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] Z))) +
      E'.map (algebraMap ℂ (Module.End ℂ R.smoothTestFunctions))) * R.kMatrixDensity E = 0 := by
  refine Matrix.ext fun α γ => LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
  set vv : ι → R.smoothTestFunctions := fun β => R.kMatrixDensity E β γ f with hvv
  have hinv : ∀ t : ℝ, ∑ β, E ⟨R.exp (t • Z), hZ t⟩ α β * (vv β : G → ℂ) (x * R.exp (t • Z)) =
      (vv α : G → ℂ) x := by
    intro t
    have := R.kMatrixTranslate_mul_apply_apply E ⟨R.exp (t • Z), hZ t⟩ (R.kMatrixDensity E) α γ f x
    rw [R.kMatrixTranslate_mul_kMatrixDensity E hE] at this
    exact this.symm
  have hd : HasDerivAt
      (fun t : ℝ => ∑ β, E ⟨R.exp (t • Z), hZ t⟩ α β * (vv β : G → ℂ) (x * R.exp (t • Z)))
      (∑ β, (E' α β * (vv β : G → ℂ) (x * R.exp ((0 : ℝ) • Z)) +
        E ⟨R.exp ((0 : ℝ) • Z), hZ 0⟩ α β *
          groupDirectionalValue I (R.expChartLieEquiv Z) (vv β) x)) 0 := by
    have := HasDerivAt.sum (u := Finset.univ) fun β _ =>
      (hE' α β).mul (R.hasDerivAt_mul_exp_groupDirectionalValue (vv β).2.1 Z x)
    convert this using 1
    funext t
    simp [Finset.sum_apply]
  have hc : HasDerivAt
      (fun t : ℝ => ∑ β, E ⟨R.exp (t • Z), hZ t⟩ α β * (vv β : G → ℂ) (x * R.exp (t • Z)))
      0 0 := by
    simp only [hinv]
    exact hasDerivAt_const _ _
  have h0 := hd.unique hc
  have h1 : (⟨R.exp ((0 : ℝ) • Z), hZ 0⟩ : R.maximalCompact) = 1 :=
    Subtype.ext (by simp)
  rw [h1, map_one] at h0
  simp only [zero_smul, R.exp_zero, mul_one, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h0
  rw [matrix_mul_apply_apply]
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.map_apply, LinearMap.add_apply,
    Submodule.coe_add, Pi.add_apply, Finset.sum_add_distrib, Module.algebraMap_end_apply,
    Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Matrix.zero_apply, LinearMap.zero_apply,
    ZeroMemClass.coe_zero, Pi.zero_apply]
  rw [← h0, add_comm]
  congr 1
  rw [Finset.sum_eq_single α (fun β _ hβ => by simp [Ne.symm hβ]) (by simp)]
  simp only [↓reduceIte]
  rw [R.envelopingTestAction_ι_tmul_apply, one_smul]

/-- `E(k) R_k` is the product of the scalar matrix `E(k)` and the diagonal matrix `R_k`. -/
theorem kMatrixTranslate_eq (E : R.maximalCompact →* Matrix ι ι ℂ) (k : R.maximalCompact) :
    R.kMatrixTranslate E k = (E k).map (algebraMap ℂ (Module.End ℂ R.smoothTestFunctions)) *
      Matrix.diagonal (fun _ => R.rightTranslateTest k) := by
  refine Matrix.ext fun α β => ?_
  simp [kMatrixTranslate, Matrix.mul_diagonal, Algebra.smul_def]

omit [DecidableEq ι] in
/-- A scalar matrix on the left: `M P_K(E) = P_K(M E)`. -/
theorem map_algebraMap_mul_kMatrixDensity (M : Matrix ι ι ℂ) (E : R.maximalCompact → Matrix ι ι ℂ)
    (hE : ∀ α β, Continuous fun k => E k α β) :
    M.map (algebraMap ℂ (Module.End ℂ R.smoothTestFunctions)) * R.kMatrixDensity E =
      R.kMatrixDensity (fun k => M * E k) := by
  refine Matrix.ext fun α γ => ?_
  simp only [Matrix.mul_apply, Matrix.map_apply, kMatrixDensity]
  rw [R.densityOperator_congr (h₂ := ∑ β, M α β • R.kExtend fun k => E k β γ)
      (fun k => by simp [Finset.sum_apply]),
    R.densityOperator_sum _ _ (fun β _ => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact continuous_const.mul (R.continuous_kExtend (hE β γ)))]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [R.densityOperator_smul _ (R.continuous_kExtend (hE β γ)), Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]

omit [DecidableEq ι] in
/-- A scalar matrix on the right: `P_K(E) M = P_K(E M)`. -/
theorem kMatrixDensity_mul_map_algebraMap (E : R.maximalCompact → Matrix ι ι ℂ)
    (hE : ∀ α β, Continuous fun k => E k α β) (M : Matrix ι ι ℂ) :
    R.kMatrixDensity E * M.map (algebraMap ℂ (Module.End ℂ R.smoothTestFunctions)) =
      R.kMatrixDensity (fun k => E k * M) := by
  refine Matrix.ext fun α γ => ?_
  simp only [Matrix.mul_apply, Matrix.map_apply, kMatrixDensity]
  rw [R.densityOperator_congr (h₂ := ∑ β, M β γ • R.kExtend fun k => E k α β)
      (fun k => by simp [Finset.sum_apply, mul_comm]),
    R.densityOperator_sum _ _ (fun β _ => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact continuous_const.mul (R.continuous_kExtend (hE α β)))]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [R.densityOperator_smul _ (R.continuous_kExtend (hE α β)), Algebra.algebraMap_eq_smul_one,
    mul_smul_comm, mul_one]

omit [Fintype ι] [DecidableEq ι] in
/-- **Transport of `P_K(E)`**: entrywise, `σ_* P_K(E) = P_K(E ∘ σ⁻¹)`. -/
theorem map_transport_kMatrixDensity (σ : R.SmoothKAutomorphism)
    (E : R.maximalCompact → Matrix ι ι ℂ) (hE : ∀ α β, Continuous fun k => E k α β) :
    (R.kMatrixDensity E).map σ.transport =
      R.kMatrixDensity (fun k => E (σ.kRestrict.symm k)) := by
  refine Matrix.ext fun α β => ?_
  simp only [Matrix.map_apply, kMatrixDensity]
  rw [σ.transport_densityOperator (R.continuous_kExtend (hE α β))]
  refine R.densityOperator_congr fun k => ?_
  rw [Function.comp_apply, ← SmoothKAutomorphism.coe_kRestrict_symm_apply, kExtend_coe,
    kExtend_coe]

omit [DecidableEq ι] in
/-- **The trace of `P_K(E)`** is the operator of `tr E(k) dk`. -/
theorem trace_kMatrixDensity (E : R.maximalCompact → Matrix ι ι ℂ)
    (hE : ∀ α β, Continuous fun k => E k α β) :
    (R.kMatrixDensity E).trace = R.densityOperator (R.kExtend fun k => (E k).trace) := by
  rw [R.densityOperator_congr (h₂ := ∑ α, R.kExtend fun k => E k α α)
      (fun k => by simp [Matrix.trace, Finset.sum_apply]),
    R.densityOperator_sum _ _ (fun α _ => R.continuous_kExtend (hE α α))]
  rfl

/-- The entries of `M E(k) M'` are `K`-finite densities. -/
theorem isKFiniteDensity_kExtend_entry (E : R.maximalCompact →* Matrix ι ι ℂ)
    (hE : ∀ α β, Continuous fun k => E k α β) (M M' : Matrix ι ι ℂ) (α β : ι) :
    R.IsKFiniteDensity (R.kExtend fun k => (M * E k * M') α β) := by
  constructor
  · simp only [kExtend_coe, Matrix.mul_apply]
    exact continuous_finsetSum _ fun γ _ =>
      (continuous_finsetSum _ fun δ _ => continuous_const.mul (hE δ γ)).mul continuous_const
  · refine (Submodule.fg_span (Set.finite_range fun γ : ι =>
      fun x : R.maximalCompact => (E x * M') γ β)).of_le ?_
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have h : (fun x : R.maximalCompact => R.kExtend (fun k => (M * E k * M') α β) ((k : G) * x)) =
        ∑ γ, (M * E k) α γ • fun x : R.maximalCompact => (E x * M') γ β := by
      funext x
      rw [← Subgroup.coe_mul, kExtend_coe, map_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (M * E k),
        Matrix.mul_apply]
      simp [Finset.sum_apply]
    show (fun x : R.maximalCompact => _) ∈ _
    rw [h]
    exact Submodule.sum_mem _ fun γ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, rfl⟩)

/-- Transport by the identity automorphism is the identity. -/
theorem SmoothKAutomorphism.transport_refl (T : Module.End ℂ R.smoothTestFunctions) :
    (SmoothKAutomorphism.refl : R.SmoothKAutomorphism).transport T = T :=
  rfl

/-- **Membership in `R(𝔤, K)`**: if the entries of `M` are operators of `U(𝔤_ℂ)`, the entries
of `M P_K(M' E M'')` lie in `R(𝔤, K)`. -/
theorem mul_kMatrixDensity_mem (E : R.maximalCompact →* Matrix ι ι ℂ)
    (hE : ∀ α β, Continuous fun k => E k α β)
    (M : Matrix ι ι (Module.End ℂ R.smoothTestFunctions))
    (hM : ∀ α β, M α β ∈ R.envelopingTestAction.range) (M' M'' : Matrix ι ι ℂ) (α β : ι) :
    (M * R.kMatrixDensity (fun k => M' * E k * M'')) α β ∈ R.kFiniteDistributionAlgebra := by
  rw [Matrix.mul_apply]
  refine sum_mem fun γ _ => ?_
  obtain ⟨u, hu⟩ := hM α γ
  rw [← hu]
  exact NonUnitalAlgebra.subset_adjoin ℂ ⟨SmoothKAutomorphism.refl, u, _,
    R.isKFiniteDensity_kExtend_entry E hE M' M'' γ β, (SmoothKAutomorphism.transport_refl R _).symm⟩

end KAverage

end Smooth

end Langlands.RealReductive.RealReductiveGroup
