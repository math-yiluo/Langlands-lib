import Langlands.Representation.RealReductive.CartanRootCharacterContinuous
import Langlands.Representation.RealReductive.CartanRootTransport
import Langlands.Representation.RealReductive.EulerPoincareMeasure
import Langlands.Representation.RealReductive.KFiniteDistributionAlgebra

/-!
# The Euler–Poincaré density is a `K`-finite density

For a finite-dimensional representation `F` of `G`, the Euler–Poincaré density
`h(g) = tr F(g) · det(1 − P ∘ Ad(g⁻¹) | 𝔭_ℂ)` is a `K`-finite density on `K`
(`RealReductiveGroup.isKFiniteDensity_eulerPoincareDensity`): its restriction to `K` is
continuous, and its left translates by `K`, restricted to `K`, span a finite-dimensional space.

For `k, x ∈ K`, `h(k x) = tr(F(k) F(x)) · det(1 − P ∘ Ad(x⁻¹) ∘ Ad(k⁻¹) ∘ ι)`. In a basis of
`𝔭_ℂ`, the matrix of `1 − P ∘ Ad(x⁻¹) ∘ Ad(k⁻¹) ∘ ι` has entries in the space `D` spanned by the
constants and the functions `x ↦ ψ(Ad(x⁻¹))` (`ψ` a linear functional on `End 𝔤_ℂ`), so its
determinant lies in `D^n`, `n = dim 𝔭_ℂ` (`det_mem_pow`); the trace factor lies in the space
`C` of functions `x ↦ ψ(F(x))` (`ψ` a linear functional on `End F`). Both `C` and `D` are
finite-dimensional (`fg_range_dualComp`), hence so is `C · D^n`, which contains every left
translate.
-/

noncomputable section

namespace Langlands.RealReductive

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u v w

section FunctionSpaces

variable {X : Type*} {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The functions `x ↦ ψ (Φ x)` as `ψ` runs over the linear functionals on `M`. -/
def dualComp (Φ : X → M) : Module.Dual ℂ M →ₗ[ℂ] (X → ℂ) :=
  LinearMap.pi fun x => Module.Dual.eval ℂ M (Φ x)

/-- Evaluation of `dualComp`. -/
theorem dualComp_apply (Φ : X → M) (ψ : Module.Dual ℂ M) (x : X) : dualComp Φ ψ x = ψ (Φ x) :=
  rfl

/-- For `M` finite-dimensional, the functions `x ↦ ψ (Φ x)` span a finite-dimensional space. -/
theorem fg_range_dualComp [FiniteDimensional ℂ M] (Φ : X → M) :
    (LinearMap.range (dualComp Φ)).FG :=
  Submodule.fg_range _

/-- A product of `|s|` elements of a submodule `D` of a commutative algebra lies in `D ^ |s|`. -/
theorem prod_mem_pow {A : Type*} [CommRing A] [Algebra ℂ A] (D : Submodule ℂ A) {ι : Type*}
    (s : Finset ι) (f : ι → A) (hf : ∀ i ∈ s, f i ∈ D) : ∏ i ∈ s, f i ∈ D ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero]
    exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Submodule.pow_succ, mul_comm (f i)]
    exact Submodule.mul_mem_mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (hf i (Finset.mem_insert_self i s))

/-- The determinant of an `n × n` matrix with entries in a submodule `D` of a commutative
algebra lies in `D ^ n`. -/
theorem det_mem_pow {A : Type*} [CommRing A] [Algebra ℂ A] (D : Submodule ℂ A) {n : Type*}
    [Fintype n] [DecidableEq n] (N : Matrix n n A) (hN : ∀ i j, N i j ∈ D) :
    N.det ∈ D ^ Fintype.card n := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun σ _ => ?_
  have h := prod_mem_pow D Finset.univ (fun i => N (σ i) i) fun i _ => hN (σ i) i
  rw [Finset.card_univ] at h
  rw [Units.smul_def]
  exact zsmul_mem h _

end FunctionSpaces

namespace RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- **The Euler–Poincaré density at `k x` in coordinates**: for a basis `b` of `𝔭_ℂ`,
`h(k x) = tr(F(k) F(x)) · det(δ_{ij} − b_i^*(P(Ad(x⁻¹) Ad(k⁻¹) b_j)))`. -/
theorem eulerPoincareDensity_mul_eq (F : HilbertRepresentation.{v, w} G) {n : Type*} [Fintype n]
    [DecidableEq n] (b : Module.Basis n ℂ (ℂ ⊗[ℝ] R.pSpace)) (k x : G) :
    R.eulerPoincareDensity F (k * x) =
      LinearMap.trace ℂ F.Space ((F.action k).toLinearMap * (F.action x).toLinearMap) *
        (Matrix.of fun i j => b.repr (b j) i - b.coord i (R.complexPProjection
          (R.complexAdjoint x⁻¹ (R.complexAdjoint k⁻¹ (R.complexPInclusion (b j)))))).det := by
  rw [eulerPoincareDensity, lefschetzDensity, ← LinearMap.det_toMatrix b]
  congr 1
  · congr 1
    ext v
    simp [map_mul]
  · congr 1
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp [mul_inv_rev]
    rfl

/-- **The Euler–Poincaré density of a finite-dimensional representation is a `K`-finite density
on `K`.** -/
theorem isKFiniteDensity_eulerPoincareDensity (F : HilbertRepresentation.{v, w} G)
    [FiniteDimensional ℂ F.Space] : R.IsKFiniteDensity (R.eulerPoincareDensity F) := by
  classical
  let b := Module.finBasis ℂ (ℂ ⊗[ℝ] R.pSpace)
  let Φ₁ : R.maximalCompact → Module.End ℂ F.Space := fun x => (F.action (x : G)).toLinearMap
  let Φ₂ : R.maximalCompact → Module.End ℂ R.complexLieAlgebra := fun x =>
    (R.complexAdjoint (x : G)⁻¹).toLinearEquiv.toLinearMap
  let C := LinearMap.range (dualComp Φ₁)
  let D := (1 : Submodule ℂ (R.maximalCompact → ℂ)) ⊔ LinearMap.range (dualComp Φ₂)
  have hC : C.FG := fg_range_dualComp Φ₁
  have hD : D.FG := by
    refine Submodule.FG.sup ?_ (fg_range_dualComp Φ₂)
    rw [Submodule.one_eq_span]
    exact Submodule.fg_span_singleton _
  have hmem : ∀ k : R.maximalCompact,
      (fun x : R.maximalCompact => R.eulerPoincareDensity F ((k : G) * x)) ∈
        C * D ^ Fintype.card (Fin (Module.finrank ℂ (ℂ ⊗[ℝ] R.pSpace))) := by
    intro k
    let N : Matrix (Fin (Module.finrank ℂ (ℂ ⊗[ℝ] R.pSpace)))
        (Fin (Module.finrank ℂ (ℂ ⊗[ℝ] R.pSpace))) (R.maximalCompact → ℂ) :=
      Matrix.of fun i j => (fun _ => b.repr (b j) i) - dualComp Φ₂
        ((b.coord i) ∘ₗ R.complexPProjection ∘ₗ
          LinearMap.applyₗ (R.complexAdjoint (k : G)⁻¹ (R.complexPInclusion (b j))))
    have heq : (fun x : R.maximalCompact => R.eulerPoincareDensity F ((k : G) * x)) =
        dualComp Φ₁ ((LinearMap.trace ℂ F.Space) ∘ₗ
          LinearMap.mulLeft ℂ (F.action (k : G)).toLinearMap) * N.det := by
      funext x
      rw [R.eulerPoincareDensity_mul_eq F b, Pi.mul_apply]
      congr 1
      exact (RingHom.map_det (Pi.evalRingHom (fun _ : R.maximalCompact => ℂ) x) N).symm
    rw [heq]
    refine Submodule.mul_mem_mul ⟨_, rfl⟩ (det_mem_pow D N fun i j => ?_)
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_one.mpr ⟨_, rfl⟩))
      (Submodule.mem_sup_right ⟨_, rfl⟩)
  refine ⟨?_, ?_⟩
  · let c := Module.finBasis ℂ F.Space
    have htr : Continuous fun x : G =>
        LinearMap.trace ℂ F.Space ((F.action 1).toLinearMap * (F.action x).toLinearMap) := by
      have h : (fun x : G =>
          LinearMap.trace ℂ F.Space ((F.action 1).toLinearMap * (F.action x).toLinearMap)) =
          fun x => ∑ i, (c.coord i ∘ₗ (F.action 1).toLinearMap) (F.action x (c i)) := by
        funext x
        rw [LinearMap.trace_eq_matrix_trace ℂ c, Matrix.trace]
        simp [LinearMap.toMatrix_apply]
      rw [h]
      refine continuous_finsetSum _ fun i _ => ?_
      exact (LinearMap.continuous_of_finiteDimensional _).comp
        (F.continuous_action.comp (continuous_id.prodMk continuous_const))
    have hdet : Continuous fun x : G =>
        (Matrix.of fun i j => b.repr (b j) i - b.coord i (R.complexPProjection
          (R.complexAdjoint x⁻¹ (R.complexAdjoint (1 : G)⁻¹ (R.complexPInclusion (b j)))))).det := by
      refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
      simp only [Matrix.of_apply]
      exact continuous_const.sub
        ((R.continuous_apply_complexAdjoint ((b.coord i) ∘ₗ R.complexPProjection) _).comp
          continuous_inv)
    have h : (fun x : G => R.eulerPoincareDensity F x) = fun x =>
        LinearMap.trace ℂ F.Space ((F.action 1).toLinearMap * (F.action x).toLinearMap) *
          (Matrix.of fun i j => b.repr (b j) i - b.coord i (R.complexPProjection
            (R.complexAdjoint x⁻¹ (R.complexAdjoint (1 : G)⁻¹
              (R.complexPInclusion (b j)))))).det := by
      funext x
      rw [← R.eulerPoincareDensity_mul_eq F b 1 x, one_mul]
    have hcont : Continuous fun x : G => R.eulerPoincareDensity F x := by
      rw [h]
      exact htr.mul hdet
    exact hcont.comp continuous_subtype_val
  · refine Submodule.FG.of_le
      (hC.mul (hD.pow (Fintype.card (Fin (Module.finrank ℂ (ℂ ⊗[ℝ] R.pSpace))))))
      (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, rfl⟩
    exact hmem k

end RealReductiveGroup

end Langlands.RealReductive
