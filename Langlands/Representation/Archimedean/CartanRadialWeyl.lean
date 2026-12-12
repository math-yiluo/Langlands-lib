import Langlands.Algebra.HarishChandra.ChevalleyRestriction
import Langlands.Algebra.HarishChandra.HarishChandraSurjectivity
import Langlands.Representation.Archimedean.CartanRadialPart

/-! # Weyl-invariant symbols in Cartan slice coordinates -/

set_option autoImplicit false

noncomputable section

open Langlands.Algebra.HarishChandra Langlands.Geometry.Manifold Module
open scoped ContDiff Manifold TensorProduct

namespace Langlands.Archimedean

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

local notation "Fℂ" => ℂ ⊗[ℝ] F
local notation "S" => SymmetricAlgebra ℂ Fℂ
local notation "W" => rootReflectionGroup H

private def sliceWeylPullback (e : Fℂ ≃ₗ[ℂ] H) (w : W) : S →ₐ[ℂ] S :=
  symmetricAlgebraDualPullback (e.dualMap.conj w.val.symm.toLinearMap)

private theorem eval_sliceWeylPullback (e : Fℂ ≃ₗ[ℂ] H) (w : W) (ξ : Dual ℂ Fℂ) (p : S) :
    SymmetricAlgebra.lift ξ (sliceWeylPullback e w p) =
      SymmetricAlgebra.lift (e.dualMap (w.val.symm (e.dualMap.symm ξ))) p := by
  rw [sliceWeylPullback, symmetricAlgebra_evaluate_pullback, LinearEquiv.conj_apply_apply]
  rfl

/-- In the slice coordinates the Weyl group acts on symbols by pulling back along
the inverse action on the Cartan dual. -/
def cartanSliceWeylAction (e : Fℂ ≃ₗ[ℂ] H) : W →* S ≃ₐ[ℂ] S := by
  letI : MulSemiringAction W S :=
    { smul := fun w p => sliceWeylPullback e w p
      one_smul := fun p => symmetricAlgebra_eval_ext fun ξ => by
        change SymmetricAlgebra.lift ξ (sliceWeylPullback e (1 : W) p) = _
        rw [eval_sliceWeylPullback]
        change SymmetricAlgebra.lift (e.dualMap (e.dualMap.symm ξ)) p = _
        rw [LinearEquiv.apply_symm_apply]
      mul_smul := fun w w' p => symmetricAlgebra_eval_ext fun ξ => by
        change SymmetricAlgebra.lift ξ (sliceWeylPullback e (w * w') p) =
          SymmetricAlgebra.lift ξ (sliceWeylPullback e w (sliceWeylPullback e w' p))
        simp only [eval_sliceWeylPullback, LinearEquiv.symm_apply_apply]
        rfl
      smul_zero := fun w => map_zero (sliceWeylPullback e w)
      smul_add := fun w => map_add (sliceWeylPullback e w)
      smul_one := fun w => map_one (sliceWeylPullback e w)
      smul_mul := fun w => map_mul (sliceWeylPullback e w) }
  letI : SMulCommClass W ℂ S := ⟨fun w c p => map_smul (sliceWeylPullback e w) c p⟩
  exact MulSemiringAction.toAlgAut W ℂ S

theorem eval_cartanSliceWeylAction (e : Fℂ ≃ₗ[ℂ] H) (w : W) (ξ : Dual ℂ Fℂ) (p : S) :
    SymmetricAlgebra.lift ξ (cartanSliceWeylAction e w p) =
      SymmetricAlgebra.lift (e.dualMap (w.val.symm (e.dualMap.symm ξ))) p :=
  eval_sliceWeylPullback e w ξ p

/-- A member of the complex Weyl orbit, restricted to the real slice directions. -/
def cartanSliceWeylRate (e : Fℂ ≃ₗ[ℂ] H) (ν : Dual ℂ H) (w : W) : F →L[ℝ] ℂ :=
  (((e.dualMap (w.val.symm ν)).restrictScalars ℝ).comp
    (TensorProduct.mk ℝ ℂ F 1)).toContinuousLinearMap

theorem cartanSliceWeylRate_injective (e : Fℂ ≃ₗ[ℂ] H) (ν : Dual ℂ H)
    (hν : Function.Injective fun w : W => w.val ν) :
    Function.Injective (cartanSliceWeylRate e ν) := by
  intro u w he
  apply inv_injective
  apply hν
  apply e.dualMap.injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro c v
  have hscale : c ⊗ₜ[ℝ] v = c • ((1 : ℂ) ⊗ₜ[ℝ] v) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hscale, map_smul, map_smul]
  exact congrArg (fun f : F →L[ℝ] ℂ => c • f v) he

theorem eval_cartanSliceWeylAction_generator (e : Fℂ ≃ₗ[ℂ] H) (ν : Dual ℂ H) (w : W) (v : F) :
    SymmetricAlgebra.lift (e.dualMap ν)
      (cartanSliceWeylAction e w (SymmetricAlgebra.ι ℂ Fℂ (1 ⊗ₜ[ℝ] v))) =
        cartanSliceWeylRate e ν w v := by
  rw [eval_cartanSliceWeylAction, LinearEquiv.symm_apply_apply, SymmetricAlgebra.lift_ι_apply]
  rfl

section Group

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤ℂ
local notation "Z" => Subalgebra.center ℂ U
local notation "tr" => fun u : U => MulOpposite.unop (vermaAntipode u)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

variable {K : LieSubalgebra ℂ (ComplexGroupLieAlgebra (𝓘(ℝ, E)) G)} {X : K}

/-- The regular Cartan radial symbols with the half-sum shift exhaust the
Weyl-invariant polynomials in slice coordinates. -/
theorem exists_cartanRadialSymbol_of_weylInvariant
    (hC : IsSplitCartan K) (hX : IsRealRegular K X) (B : SortedWeightBasis K X)
    (C : WeightBasis K) (e : Fℂ ≃ₗ[ℂ] K) (p : S) (hp : ∀ w, cartanSliceWeylAction e w p = p) :
    ∃ z : Z, cartanRadialSymbol B (C.rho X) e z = p := by
  let toCartan := SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ K).comp (-e.toLinearMap))
  let toSlice := SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ Fℂ).comp (-e.symm.toLinearMap))
  have hcomp : toSlice.comp toCartan = AlgHom.id ℂ S := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro v
    simp [toSlice, toCartan]
  have heval (ν : Dual ℂ K) :
      (SymmetricAlgebra.lift ν).comp toCartan = SymmetricAlgebra.lift (e.dualMap (-ν)) := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro v
    simp [toCartan]
  have hinv (w : rootReflectionGroup K) (ν : Dual ℂ K) :
      SymmetricAlgebra.lift (w.val ν) (toCartan p) = SymmetricAlgebra.lift ν (toCartan p) := by
    change ((SymmetricAlgebra.lift (w.val ν)).comp toCartan) p =
      ((SymmetricAlgebra.lift ν).comp toCartan) p
    rw [heval, heval]
    have h := congrArg (SymmetricAlgebra.lift (e.dualMap (-ν))) (hp w⁻¹)
    rw [eval_cartanSliceWeylAction, LinearEquiv.symm_apply_apply] at h
    change SymmetricAlgebra.lift (e.dualMap (w.val (-ν))) p = _ at h
    simpa only [map_neg] using h
  let q : reflectionInvariantSubalgebra K := ⟨toCartan p, hinv⟩
  obtain ⟨u, hu⟩ := harishChandraMap_surjective chevalleyRestriction hC hX B C q
  refine ⟨⟨tr u.val, vermaAntipode_unop_mem_center u⟩, ?_⟩
  change toSlice (B.shiftedProjection (C.rho X) (tr (tr u.val))) = p
  rw [vermaAntipode_unop_involutive, ← harishChandraMap_apply hC hX B C, hu]
  exact DFunLike.congr_fun hcomp p

end Group

end Langlands.Archimedean
