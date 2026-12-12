import Langlands.Analysis.CompactGroupAverage
import Langlands.Representation.RealReductive.CartanRootCharacterContinuous
import Langlands.Representation.RealReductive.CartanRootTransport
import Langlands.Representation.RealReductive.LefschetzDensityKFiniteStatement

/-! # Proof of `K`-finiteness of the Lefschetz density -/

noncomputable section

open Langlands.Analysis
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

private theorem isLeftFinite_of_linear_family
    {K E : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (M : E →ₗ[ℂ] C(K, ℂ)) (f : C(K, ℂ))
    (hf : ∀ a : K, ∃ y : E, ∀ k : K, M y k = f (a⁻¹ * k)) :
    IsLeftFinite f := by
  apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range M)
  rw [Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  obtain ⟨y, hy⟩ := hf a
  exact ⟨y, ContinuousMap.ext hy⟩

private def leftFiniteAlgebra (K : Type*) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] : Subalgebra ℂ C(K, ℂ) where
  carrier := {f | IsLeftFinite f}
  mul_mem' := IsLeftFinite.mul
  add_mem' := IsLeftFinite.add
  algebraMap_mem' := isLeftFinite_algebraMap

private theorem fg_left_translate_span
    {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    {f : C(K, ℂ)} (hf : IsLeftFinite f) :
    (Submodule.span ℂ (Set.range fun a : K => fun k : K => f (a * k))).FG := by
  let W := Submodule.span ℂ (Set.range fun a : K =>
    f.comp ⟨fun k => a⁻¹ * k, continuous_const.mul continuous_id⟩)
  let coeMap := ContinuousMap.coeFnLinearMap ℂ (α := K) (M := ℂ)
  have hW : W.FG := (Submodule.fg_iff_finiteDimensional W).mpr hf
  have := (Submodule.fg_iff_finiteDimensional _).mp (hW.map coeMap)
  apply (Submodule.fg_iff_finiteDimensional _).mpr
  apply Submodule.finiteDimensional_of_le (S₂ := W.map coeMap)
  rw [Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  let t := f.comp ⟨fun k => (a⁻¹)⁻¹ * k, continuous_const.mul continuous_id⟩
  exact ⟨t, Submodule.subset_span ⟨a⁻¹, rfl⟩, funext fun k => by
    change f ((a⁻¹)⁻¹ * k) = f (a * k)
    rw [inv_inv]⟩

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

private def twistedCoefficient (F : HilbertRepresentation.{v, w} G)
    [FiniteDimensional ℂ F.Space] : Module.End ℂ F.Space →ₗ[ℂ] C(R.maximalCompact, ℂ) where
  toFun A :=
    ⟨fun k => LinearMap.trace ℂ F.Space (A * (F.action k).toLinearMap), by
      let b := Module.finBasis ℂ F.Space
      simp_rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Matrix.diag_apply,
        LinearMap.toMatrix_apply, ← b.coord_apply]
      change Continuous fun k : R.maximalCompact =>
        ∑ i, b.coord i (A (F.action k (b i)))
      exact continuous_finsetSum _ fun i _ =>
        ((b.coord i).comp A).continuous_of_finiteDimensional.comp
          (F.continuous_action.comp (continuous_subtype_val.prodMk continuous_const))⟩
  map_add' A B := ContinuousMap.ext fun k => by
    change LinearMap.trace ℂ F.Space ((A + B) * (F.action k).toLinearMap) = _
    rw [add_mul, map_add]
    rfl
  map_smul' c A := ContinuousMap.ext fun k => by
    change LinearMap.trace ℂ F.Space ((c • A) * (F.action k).toLinearMap) = _
    rw [smul_mul_assoc, map_smul]
    rfl

private theorem twistedCoefficient_mem (F : HilbertRepresentation.{v, w} G)
    [FiniteDimensional ℂ F.Space] (A : Module.End ℂ F.Space) :
    twistedCoefficient R F A ∈ leftFiniteAlgebra R.maximalCompact := by
  apply isLeftFinite_of_linear_family (twistedCoefficient R F)
  intro a
  refine ⟨A * (F.action (a : G)⁻¹).toLinearMap, fun k => ?_⟩
  change LinearMap.trace ℂ F.Space (A * (F.action (a : G)⁻¹).toLinearMap *
      (F.action (k : G)).toLinearMap) =
    LinearMap.trace ℂ F.Space (A * (F.action ((a : G)⁻¹ * (k : G))).toLinearMap)
  rw [F.action.map_mul, mul_assoc]
  rfl

private def adjointCoefficient (ℓ : R.complexLieAlgebra →ₗ[ℂ] ℂ) :
    R.complexLieAlgebra →ₗ[ℂ] C(R.maximalCompact, ℂ) where
  toFun X :=
    ⟨fun k => ℓ (R.complexAdjoint (k : G)⁻¹ X),
      (R.continuous_apply_complexAdjoint ℓ X).comp continuous_subtype_val.inv⟩
  map_add' X Y := ContinuousMap.ext fun k => by simp
  map_smul' c X := ContinuousMap.ext fun k => by simp

private theorem adjointCoefficient_mem (ℓ : R.complexLieAlgebra →ₗ[ℂ] ℂ)
    (X : R.complexLieAlgebra) : adjointCoefficient R ℓ X ∈ leftFiniteAlgebra R.maximalCompact := by
  apply isLeftFinite_of_linear_family (adjointCoefficient R ℓ)
  intro a
  refine ⟨R.complexAdjoint (a : G) X, fun k => ?_⟩
  change ℓ (R.complexAdjoint (k : G)⁻¹ (R.complexAdjoint (a : G) X)) =
    ℓ (R.complexAdjoint ((a : G)⁻¹ * (k : G))⁻¹ X)
  rw [mul_inv_rev, inv_inv, R.complexAdjoint_mul_apply]

/-- The density of the finite-dimensional twisted coefficient representation
is a `K`-finite distribution. -/
theorem lefschetzDensityKFinite : LefschetzDensityKFiniteStatement.{u, v, w} := by
  classical
  intro 𝔸 _ _ _ _ _ G _ _ _ R F _ θF L
  let b := Module.finBasis ℂ (ℂ ⊗[ℝ] R.pSpace)
  let A := leftFiniteAlgebra R.maximalCompact
  let d : Matrix _ _ A := fun i j =>
    (if i = j then 1 else 0) -
      ⟨adjointCoefficient R (b.coord i ∘ₗ R.complexPProjection) (L (R.complexPInclusion (b j))),
        adjointCoefficient_mem R _ _⟩
  let t : A := ⟨twistedCoefficient R F θF.toLinearMap, twistedCoefficient_mem R _ _⟩
  let c : A := t * d.det
  have hc (k : R.maximalCompact) :
      (c : C(R.maximalCompact, ℂ)) k = R.lefschetzDensity F θF L k := by
    let eval := (ContinuousMap.evalAlgHom ℂ ℂ k).comp A.val
    change eval (t * d.det) = _
    rw [map_mul, eval.map_det, RealReductiveGroup.lefschetzDensity]
    congr 1
    rw [← LinearMap.det_toMatrix b]
    congr 1
    apply Matrix.ext
    intro i j
    change eval (d i j) = _
    rw [map_sub (LinearMap.toMatrix b b)]
    simp only [d, map_sub, Matrix.sub_apply, LinearMap.toMatrix_one, Matrix.one_apply]
    congr 1
    · split_ifs <;> simp
    · rw [LinearMap.toMatrix_apply, ← b.coord_apply]
      rfl
  have hcont : Continuous fun k : R.maximalCompact => R.lefschetzDensity F θF L k :=
    (c : C(R.maximalCompact, ℂ)).continuous.congr hc
  have hfinite := fg_left_translate_span c.property
  have hd : R.IsKFiniteDensity (R.lefschetzDensity F θF L) := by
    refine ⟨hcont, ?_⟩
    convert hfinite using 3
    funext a k
    exact (hc (a * k)).symm
  refine ⟨hd, NonUnitalAlgebra.subset_adjoin ℂ
    ⟨RealReductiveGroup.SmoothKAutomorphism.refl (R := R), 1, _, hd, ?_⟩⟩
  rw [map_one, one_mul]
  rfl

end Langlands.RealReductive
