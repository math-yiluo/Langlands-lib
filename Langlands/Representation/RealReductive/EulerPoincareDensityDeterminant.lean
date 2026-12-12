import Langlands.Representation.RealReductive.CasimirElement
import Langlands.Representation.RealReductive.EulerPoincareMeasure
import Langlands.Representation.RealReductive.InfinitesimalFactorialBound
import Langlands.Representation.RealReductive.KFiniteLaplacian
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The determinant factor of the Euler–Poincaré density on `K`

Let `P : 𝔤 → 𝔭` be the projection along `𝔨` and `ι : 𝔭 → 𝔤` the inclusion. The Euler–Poincaré
density `h(g) = tr F(g) · det(1 − P ∘ Ad(g⁻¹) ∘ ι | 𝔭_ℂ)` (`eulerPoincareDensity`) has the real
determinant `det(1 − P ∘ Ad(g⁻¹) ∘ ι | 𝔭)` as its second factor
(`eulerPoincareDensity_eq_trace_mul_det`). For `k ∈ K`:

* `det(1 − P ∘ Ad(k⁻¹) ∘ ι | 𝔭) = det(1 − Ad(k) ∘ ι ∘ P | 𝔤)`, the form of the determinant
  in `RegularizedMeasureOrbitalStatement` (`det_one_sub_adjoint_inv_eq`). The proof uses that
  `Ad(k)` preserves `𝔨` and `𝔭` and is orthogonal for the trace form `R.lieTraceForm`, for which
  `𝔨 ⊥ 𝔭`;
* it is not zero when `Ad(k)` fixes no non-zero vector of `𝔭`
  (`det_one_sub_adjoint_comp_projection_ne_zero`), and zero otherwise
  (`det_one_sub_adjoint_inv_eq_zero`);
* `h` is invariant under conjugation by `K` (`eulerPoincareDensity_conj`).
-/

noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

namespace Langlands.RealReductive

/-- **Sylvester's determinant identity for linear maps**: `det(1 − g ∘ f) = det(1 − f ∘ g)` for
`f : M → N` and `g : N → M` between finite-dimensional spaces. -/
theorem det_one_sub_comp_comm {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (f : M →ₗ[K] N) (g : N →ₗ[K] M) :
    LinearMap.det (1 - g ∘ₗ f) = LinearMap.det (1 - f ∘ₗ g) := by
  classical
  let b := Module.finBasis K M
  let c := Module.finBasis K N
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix c, map_sub, map_sub,
    LinearMap.toMatrix_one, LinearMap.toMatrix_one, LinearMap.toMatrix_comp b c b,
    LinearMap.toMatrix_comp c b c]
  exact Matrix.det_one_sub_mul_comm _ _

namespace RealReductiveGroup

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

local notation "P" =>
  Submodule.projectionOnto R.pSpace R.realKAlgebra.toSubmodule R.isCompl_realKAlgebra_pSpace.symm

local notation "ι" => R.pSpace.subtype

/-- The second factor of the Euler–Poincaré density, `P_ℂ ∘ Ad(g) ∘ ι_ℂ`, is the
complexification of `P ∘ Ad(g) ∘ ι`. -/
theorem complexPProjection_comp_complexAdjoint_baseChange (g : G) :
    R.complexPProjection ∘ₗ (R.complexAdjoint g).toLinearEquiv.toLinearMap ∘ₗ LinearMap.id ∘ₗ
        R.complexPInclusion =
      (P ∘ₗ (R.adjoint g).toLinearMap ∘ₗ ι).baseChange ℂ := by
  rw [LinearMap.id_comp, complexPProjection, complexPInclusion, LinearMap.baseChange_comp,
    LinearMap.baseChange_comp]
  rfl

/-- **The Euler–Poincaré density through a real determinant**:
`h(g) = tr F(g) · det(1 − P ∘ Ad(g⁻¹) ∘ ι | 𝔭)`. -/
theorem eulerPoincareDensity_eq_trace_mul_det (F : HilbertRepresentation.{v, w} G) (g : G) :
    R.eulerPoincareDensity F g =
      LinearMap.trace ℂ F.Space (F.action g).toLinearMap *
        ((LinearMap.det (1 - P ∘ₗ (R.adjoint g⁻¹).toLinearMap ∘ₗ ι) : ℝ) : ℂ) := by
  rw [eulerPoincareDensity, lefschetzDensity, complexPProjection_comp_complexAdjoint_baseChange,
    ← LinearMap.baseChange_one, ← LinearMap.baseChange_sub, LinearMap.det_baseChange]
  rfl

/-! ### `Ad(k)` and the Cartan decomposition -/

/-- `Ad(k) = R.maximalCompactAdjoint k` is `R.adjoint k`. -/
theorem maximalCompactAdjoint_eq_adjoint (k : R.maximalCompact) :
    R.maximalCompactAdjoint k = R.adjoint (k : G) :=
  rfl

/-- `ι ∘ P` commutes with `Ad(k)` for `k ∈ K`: `Ad(k)` preserves `𝔨` and `𝔭`. -/
theorem projection_adjoint (k : R.maximalCompact) (X : R.lieAlgebra) :
    P (R.adjoint (k : G) X) = P (R.adjoint (k : G) (P X : R.lieAlgebra)) := by
  have hX := Submodule.projection_add_projection_eq_self R.isCompl_realKAlgebra_pSpace.symm X
  have hK : R.adjoint (k : G) ((Submodule.projectionOnto R.realKAlgebra.toSubmodule R.pSpace
      R.isCompl_realKAlgebra_pSpace X : R.lieAlgebra)) ∈ R.realKAlgebra.toSubmodule :=
    R.maximalCompactAdjoint_mem_realKAlgebra k (Submodule.coe_mem _)
  conv_lhs => rw [← hX]
  simp only [Submodule.projection, LinearMap.coe_comp, Function.comp_apply,
    Submodule.coe_subtype, map_add, Submodule.projectionOnto_apply_of_mem_right _ hK, add_zero]

/-- `Ad(k)` maps `𝔭` into `𝔭`, so `ι (P (Ad(k) Y)) = Ad(k) Y` for `Y ∈ 𝔭`. -/
theorem subtype_projection_adjoint (k : R.maximalCompact) (Y : R.pSpace) :
    (P (R.adjoint (k : G) (Y : R.lieAlgebra)) : R.lieAlgebra) = R.adjoint (k : G) Y := by
  have hY : R.adjoint (k : G) (Y : R.lieAlgebra) ∈ R.pSpace :=
    InfinitesimalBound.maximalCompactAdjoint_mem_pSpace k Y.2
  rw [Submodule.projectionOnto_apply_of_mem_left _ hY]

/-- `Ad(k)` restricted to `𝔭`, `A_k = P ∘ Ad(k) ∘ ι`, is multiplicative on `K`. -/
theorem pAdjoint_mul (k k' : R.maximalCompact) :
    P ∘ₗ (R.adjoint ((k : G) * k')).toLinearMap ∘ₗ ι =
      (P ∘ₗ (R.adjoint (k : G)).toLinearMap ∘ₗ ι) ∘ₗ
        (P ∘ₗ (R.adjoint (k' : G)).toLinearMap ∘ₗ ι) := by
  refine LinearMap.ext fun Y => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, map_mul,
    LinearEquiv.coe_coe, LinearEquiv.mul_apply]
  rw [subtype_projection_adjoint R k' Y]

/-- `A_1 = 1`. -/
theorem pAdjoint_one :
    P ∘ₗ (R.adjoint (1 : G)).toLinearMap ∘ₗ ι = 1 := by
  refine LinearMap.ext fun Y => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, map_one,
    LinearEquiv.coe_coe, LinearEquiv.coe_one, id_eq, Module.End.one_apply]
  exact Submodule.projectionOnto_apply_left _ Y

/-- `Ad(k)` restricted to `𝔭`, as a linear automorphism of `𝔭`. -/
def pAdjoint (k : R.maximalCompact) : R.pSpace ≃ₗ[ℝ] R.pSpace :=
  LinearEquiv.ofLinearMap (P ∘ₗ (R.adjoint (k : G)).toLinearMap ∘ₗ ι)
    (P ∘ₗ (R.adjoint ((k⁻¹ : R.maximalCompact) : G)).toLinearMap ∘ₗ ι)
    (by rw [← pAdjoint_mul, ← Subgroup.coe_mul, mul_inv_cancel, OneMemClass.coe_one,
      pAdjoint_one]; rfl)
    (by rw [← pAdjoint_mul, ← Subgroup.coe_mul, inv_mul_cancel, OneMemClass.coe_one,
      pAdjoint_one]; rfl)

theorem pAdjoint_apply (k : R.maximalCompact) (Y : R.pSpace) :
    R.pAdjoint k Y = P (R.adjoint (k : G) (Y : R.lieAlgebra)) :=
  rfl

/-! ### Conjugation invariance -/

omit [IsTopologicalGroup G] in
/-- The character of a finite-dimensional representation is a class function:
`tr F(a g a⁻¹) = tr F(g)`. -/
theorem trace_action_conj (F : HilbertRepresentation.{v, w} G) [FiniteDimensional ℂ F.Space]
    (a x : G) :
    LinearMap.trace ℂ F.Space (F.action (a * x * a⁻¹)).toLinearMap =
      LinearMap.trace ℂ F.Space (F.action x).toLinearMap := by
  have hF : ((F.action (a * x * a⁻¹)).toLinearMap : Module.End ℂ F.Space) =
      (F.action a).toLinearMap * ((F.action x).toLinearMap * (F.action a⁻¹).toLinearMap) := by
    rw [map_mul, map_mul, mul_assoc]
    rfl
  have hk : ((F.action a⁻¹).toLinearMap : Module.End ℂ F.Space) *
      (F.action a).toLinearMap = 1 := by
    rw [← ContinuousLinearMap.toLinearMap_mul, ← map_mul, inv_mul_cancel, map_one]
    rfl
  rw [hF, LinearMap.trace_mul_comm, mul_assoc, hk, mul_one]

/-- **The Euler–Poincaré density is invariant under conjugation by `K`.** -/
theorem eulerPoincareDensity_conj (F : HilbertRepresentation.{v, w} G) [FiniteDimensional ℂ F.Space]
    (k : R.maximalCompact) (x : G) :
    R.eulerPoincareDensity F ((k : G) * x * (k : G)⁻¹) = R.eulerPoincareDensity F x := by
  rw [eulerPoincareDensity_eq_trace_mul_det, eulerPoincareDensity_eq_trace_mul_det]
  congr 1
  · exact trace_action_conj F (k : G) x
  · have h : P ∘ₗ (R.adjoint ((k : G) * x * (k : G)⁻¹)⁻¹).toLinearMap ∘ₗ ι =
        (R.pAdjoint k).toLinearMap ∘ₗ (P ∘ₗ (R.adjoint x⁻¹).toLinearMap ∘ₗ ι) ∘ₗ
          (R.pAdjoint k).symm.toLinearMap := by
      refine LinearMap.ext fun Y => ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        LinearEquiv.coe_coe, mul_inv_rev, inv_inv, map_mul, LinearEquiv.mul_apply]
      rw [pAdjoint_apply, projection_adjoint R k]
      have hs : ((R.pAdjoint k).symm Y : R.lieAlgebra) = R.adjoint ((k : G)⁻¹) Y := by
        rw [← Subgroup.coe_inv]
        exact subtype_projection_adjoint R k⁻¹ Y
      rw [hs]
    have h2 : (1 : Module.End ℝ R.pSpace) -
          P ∘ₗ (R.adjoint ((k : G) * x * (k : G)⁻¹)⁻¹).toLinearMap ∘ₗ ι =
        (R.pAdjoint k).toLinearMap ∘ₗ (1 - P ∘ₗ (R.adjoint x⁻¹).toLinearMap ∘ₗ ι) ∘ₗ
          (R.pAdjoint k).symm.toLinearMap := by
      rw [h]
      refine LinearMap.ext fun Y => ?_
      simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.coe_comp,
        Function.comp_apply, LinearEquiv.coe_coe, map_sub, LinearEquiv.apply_symm_apply]
    rw [h2, LinearMap.det_conj]

/-! ### The determinant on `𝔤` and the determinant on `𝔭` -/

theorem lieTraceForm_sub_left (x y z : R.lieAlgebra) :
    R.lieTraceForm (x - y) z = R.lieTraceForm x z - R.lieTraceForm y z := by
  simp only [lieTraceForm, AddSubgroupClass.coe_sub, map_sub, LinearMap.sub_apply]

theorem lieTraceForm_sub_right (x y z : R.lieAlgebra) :
    R.lieTraceForm x (y - z) = R.lieTraceForm x y - R.lieTraceForm x z := by
  simp only [lieTraceForm, AddSubgroupClass.coe_sub, map_sub]

theorem lieTraceForm_add_left (x y z : R.lieAlgebra) :
    R.lieTraceForm (x + y) z = R.lieTraceForm x z + R.lieTraceForm y z := by
  simp only [lieTraceForm, AddMemClass.coe_add, map_add, LinearMap.add_apply]

/-- `Ad(k)` is orthogonal for the trace form: `⟨Ad(k) x, y⟩ = ⟨x, Ad(k⁻¹) y⟩`. -/
theorem lieTraceForm_maximalCompactAdjoint_left (k : R.maximalCompact) (x y : R.lieAlgebra) :
    R.lieTraceForm (R.maximalCompactAdjoint k x) y =
      R.lieTraceForm x (R.adjoint (k : G)⁻¹ y) := by
  have h : R.maximalCompactAdjoint k (R.adjoint (k : G)⁻¹ y) = y := by
    rw [maximalCompactAdjoint_eq_adjoint, ← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel,
      map_one]
    rfl
  rw [← lieTraceForm_maximalCompactAdjoint k x (R.adjoint (k : G)⁻¹ y), h]

/-- `⟨x, ι P y⟩ = ⟨ι P x, ι P y⟩`, as `𝔨 ⊥ 𝔭` for the trace form. -/
theorem lieTraceForm_projection_right (x y : R.lieAlgebra) :
    R.lieTraceForm x (P y : R.lieAlgebra) =
      R.lieTraceForm (P x : R.lieAlgebra) (P y : R.lieAlgebra) := by
  have hx := Submodule.projection_add_projection_eq_self R.isCompl_realKAlgebra_pSpace.symm x
  have h0 : R.lieTraceForm ((Submodule.projectionOnto R.realKAlgebra.toSubmodule R.pSpace
      R.isCompl_realKAlgebra_pSpace x : R.lieAlgebra)) (P y : R.lieAlgebra) = 0 :=
    R.lieTraceForm_eq_zero_of_mem (Submodule.coe_mem _) (Submodule.coe_mem _)
  conv_lhs => rw [← hx]
  rw [Submodule.projection, Submodule.projection, lieTraceForm_add_left]
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
  rw [h0, add_zero]

/-- The projection `ι ∘ P` onto `𝔭` along `𝔨` is symmetric for the trace form. -/
theorem lieTraceForm_projection (x y : R.lieAlgebra) :
    R.lieTraceForm x (P y : R.lieAlgebra) = R.lieTraceForm (P x : R.lieAlgebra) y := by
  rw [lieTraceForm_projection_right R x y, R.lieTraceForm_comm _ y,
    lieTraceForm_projection_right R y x, R.lieTraceForm_comm]

/-- Two endomorphisms of `𝔤` adjoint to each other for the trace form have the same
determinant: their matrices in an orthonormal basis are transposes of each other. -/
theorem det_eq_of_lieTraceForm_adjoint {T S : Module.End ℝ R.lieAlgebra}
    (h : ∀ x y, R.lieTraceForm x (T y) = R.lieTraceForm (S x) y) :
    LinearMap.det T = LinearMap.det S := by
  classical
  obtain ⟨N, Y, -, hY, -⟩ := R.exists_adapted_orthonormal_basis
  rw [← LinearMap.det_toMatrix Y T, ← LinearMap.det_toMatrix Y S, ← Matrix.det_transpose]
  congr 1
  ext a b
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    repr_eq_lieTraceForm hY, repr_eq_lieTraceForm hY, h, R.lieTraceForm_comm]

/-- **The determinant of `RegularizedMeasureOrbitalStatement` on `𝔭`**: for `k ∈ K`,
`det(1 − Ad(k) ∘ ι ∘ P | 𝔤) = det(1 − P ∘ Ad(k⁻¹) ∘ ι | 𝔭)`. -/
theorem det_one_sub_adjoint_inv_eq (k : R.maximalCompact) :
    LinearMap.det ((1 : Module.End ℝ R.lieAlgebra) -
        (R.maximalCompactAdjoint k).toLinearMap ∘ₗ (ι ∘ₗ P)) =
      LinearMap.det (1 - P ∘ₗ (R.adjoint (k : G)⁻¹).toLinearMap ∘ₗ ι) := by
  rw [show P ∘ₗ (R.adjoint (k : G)⁻¹).toLinearMap ∘ₗ ι =
      (P ∘ₗ (R.adjoint (k : G)⁻¹).toLinearMap) ∘ₗ ι from rfl,
    ← det_one_sub_comp_comm (P ∘ₗ (R.adjoint (k : G)⁻¹).toLinearMap) ι]
  refine (det_eq_of_lieTraceForm_adjoint R fun x y => ?_).symm
  simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.coe_comp, Function.comp_apply,
    Submodule.coe_subtype, LinearEquiv.coe_coe]
  rw [lieTraceForm_sub_right, lieTraceForm_sub_left, lieTraceForm_maximalCompactAdjoint_left,
    lieTraceForm_projection]

/-- If `Ad(k)` fixes no non-zero vector of `𝔭`, then `det(1 − Ad(k) ∘ ι ∘ P | 𝔤) ≠ 0`. -/
theorem det_one_sub_adjoint_comp_projection_ne_zero (k : R.maximalCompact)
    (hk : ∀ X ∈ R.pSpace, R.maximalCompactAdjoint k X = X → X = 0) :
    LinearMap.det ((1 : Module.End ℝ R.lieAlgebra) -
        (R.maximalCompactAdjoint k).toLinearMap ∘ₗ (ι ∘ₗ P)) ≠ 0 := by
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot']
  intro x hx
  simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.coe_comp, Function.comp_apply,
    Submodule.coe_subtype, LinearEquiv.coe_coe, sub_eq_zero] at hx
  have hxp : x ∈ R.pSpace := by
    rw [hx]
    exact InfinitesimalBound.maximalCompactAdjoint_mem_pSpace k (Submodule.coe_mem _)
  have hPx : (P x : R.lieAlgebra) = x := by
    rw [Submodule.projectionOnto_apply_of_mem_left _ hxp]
  rw [hPx] at hx
  exact hk x hxp hx.symm

/-- If `Ad(k)` fixes a non-zero vector of `𝔭`, then `det(1 − P ∘ Ad(k⁻¹) ∘ ι | 𝔭) = 0`. -/
theorem det_one_sub_adjoint_inv_eq_zero (k : R.maximalCompact) {X : R.lieAlgebra}
    (hX : X ∈ R.pSpace) (hX0 : X ≠ 0) (hkX : R.maximalCompactAdjoint k X = X) :
    LinearMap.det (1 - P ∘ₗ (R.adjoint (k : G)⁻¹).toLinearMap ∘ₗ ι) = 0 := by
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Ne, LinearMap.ker_eq_bot']
  intro h
  refine hX0 (congrArg Subtype.val (h ⟨X, hX⟩ ?_))
  have h1 : R.adjoint (k : G)⁻¹ X = X := by
    conv_lhs => rw [← hkX]
    rw [maximalCompactAdjoint_eq_adjoint, ← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel,
      map_one]
    rfl
  simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.coe_comp, Function.comp_apply,
    Submodule.coe_subtype, LinearEquiv.coe_coe, h1, Submodule.projectionOnto_apply_left _ ⟨X, hX⟩,
    sub_self]

/-- If `Ad(k)` fixes a non-zero vector of `𝔭`, the Euler–Poincaré density vanishes at `k`. -/
theorem eulerPoincareDensity_eq_zero_of_fixed (F : HilbertRepresentation.{v, w} G)
    (k : R.maximalCompact) {X : R.lieAlgebra} (hX : X ∈ R.pSpace) (hX0 : X ≠ 0)
    (hkX : R.maximalCompactAdjoint k X = X) :
    R.eulerPoincareDensity F k = 0 := by
  rw [eulerPoincareDensity_eq_trace_mul_det, det_one_sub_adjoint_inv_eq_zero R k hX hX0 hkX,
    Complex.ofReal_zero, mul_zero]

/-- **The Euler–Poincaré density on `K` through the determinant on `𝔤`**:
`h(k) = tr F(k) · det(1 − Ad(k) ∘ ι ∘ P | 𝔤)` for `k ∈ K`. -/
theorem eulerPoincareDensity_eq_trace_mul_det_lieAlgebra (F : HilbertRepresentation.{v, w} G)
    (k : R.maximalCompact) :
    R.eulerPoincareDensity F k =
      LinearMap.trace ℂ F.Space (F.action k).toLinearMap *
        ((LinearMap.det ((1 : Module.End ℝ R.lieAlgebra) -
          (R.maximalCompactAdjoint k).toLinearMap ∘ₗ (ι ∘ₗ P)) : ℝ) : ℂ) := by
  rw [eulerPoincareDensity_eq_trace_mul_det, det_one_sub_adjoint_inv_eq]

end RealReductiveGroup

end Langlands.RealReductive
