import Langlands.Representation.RealReductive.HilbertSubrepresentationDescentStatement
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof

/-!
# Temperedness and characters of Hilbert subrepresentations
-/

set_option autoImplicit false

namespace Langlands.RealReductive

open Filter Topology
open scoped TensorProduct
open Langlands.Archimedean (envelopingAction envelopingAction_intertwine
  kFiniteVectors linearRepresentation)
open Langlands.FiniteVectors (IsFiniteVector)

universe u v w w'

/-- Equivariant linear isometries transfer temperedness and the two scalar
actions to their domains. -/
theorem hilbertSubrepresentationDescent :
    HilbertSubrepresentationDescentStatement.{u, v, w, w'} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R π τ ι hι
  let kIntertwiner : Representation.IntertwiningMap
      ((linearRepresentation π.action).comp R.maximalCompact.subtype)
        ((linearRepresentation τ.action).comp R.maximalCompact.subtype) :=
    ⟨ι.toLinearMap, fun k => LinearMap.ext (hι (k : G))⟩
  have finiteMap {x : π.Space}
      (hx : x ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact) :
      ι x ∈ kFiniteVectors (linearRepresentation τ.action) R.maximalCompact :=
    IsFiniteVector.map kIntertwiner hx
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ μ hτ
    refine ⟨?_, fun p hp x hx y hy => ?_⟩
    · intro g x y
      rw [← ι.inner_map_map (π.action (g : G) x) (π.action (g : G) y),
        hι, hι, hτ.1 g (ι x) (ι y), ι.inner_map_map]
    · have hcoeff :
          (fun g : R.zeroGroup => inner ℂ x (π.action (g : G) y)) =
            fun g : R.zeroGroup => inner ℂ (ι x) (τ.action (g : G) (ι y)) := by
        funext g
        rw [← hι, ι.inner_map_map]
      rw [hcoeff]
      exact hτ.2 p hp (ι x) (finiteMap hx) (ι y) (finiteMap hy)
  · intro ω hω z x
    apply ι.injective
    change ι (π.action (z : G) x) = ι ((ω z : ℂ) • x)
    rw [hι, map_smul]
    exact hω z (ι x)
  · intro χ
    rintro ⟨ρτ, dτ, hHCτ, hχ⟩
    let dπ := harishChandraLieAction R π.toFrechet
    have hHCπ := isHarishChandraModuleOf_harishChandra R π.toFrechet
    have derivativeMap {X : R.lieAlgebra} {x y : π.Space}
        (h : HasLieDerivativeFrechet R π.toFrechet X x y) :
        HasLieDerivativeFrechet R τ.toFrechet X (ι x) (ι y) := by
      let ιℝ := ι.toContinuousLinearMap.restrictScalars ℝ
      change Tendsto _ _ _ at h ⊢
      refine ((ιℝ.continuous.tendsto y).comp h).congr (fun t => ?_)
      change ιℝ (t⁻¹ • (π.action (R.exp (t • X)) x - x)) =
        t⁻¹ • (τ.action (R.exp (t • X)) (ι x) - ι x)
      rw [map_smul, map_sub]
      change t⁻¹ • (ι (π.action (R.exp (t • X)) x) - ι x) = _
      rw [hι]
    have smoothMap {x : π.Space} (hx : x ∈ smoothVectorsFrechet R π.toFrechet) :
        ι x ∈ smoothVectorsFrechet R τ.toFrechet := by
      have hxWords := (mem_smoothVectorsFrechet_iff R π.toFrechet x).mp hx
      have hWords (Xs : List R.lieAlgebra) :
          ι (iteratedLieDerivativeFrechet R π.toFrechet Xs x) =
            iteratedLieDerivativeFrechet R τ.toFrechet Xs (ι x) := by
        induction Xs with
        | nil => rfl
        | cons X Xs ih =>
          change ι (lieDerivativeFrechet R π.toFrechet X
            (iteratedLieDerivativeFrechet R π.toFrechet Xs x)) =
              lieDerivativeFrechet R τ.toFrechet X (iteratedLieDerivativeFrechet R τ.toFrechet Xs (ι x))
          rw [← ih]
          exact (derivativeMap ((hxWords Xs).1 X)).lieDerivativeFrechet_eq.symm
      refine (mem_smoothVectorsFrechet_iff R τ.toFrechet (ι x)).mpr (fun Xs => ?_)
      refine ⟨fun X => ?_, ?_⟩
      · rw [← hWords Xs, ← hWords (X :: Xs)]
        exact derivativeMap ((hxWords Xs).1 X)
      · exact τ.continuous_action.comp (continuous_id.prodMk continuous_const)
    let toHC : harishChandraSpace R π.toFrechet →ₗ[ℂ] harishChandraSpace R τ.toFrechet :=
      (ι.toLinearMap.comp (harishChandraSpace R π.toFrechet).subtype).codRestrict _
        (fun x => ⟨finiteMap x.property.1, smoothMap x.property.2⟩)
    have toHC_injective : Function.Injective toHC := fun _ _ h =>
      Subtype.ext (ι.injective (congrArg Subtype.val h))
    have realIntertwines (X : R.lieAlgebra) (x : harishChandraSpace R π.toFrechet) :
        toHC (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) x) = dτ ((1 : ℂ) ⊗ₜ[ℝ] X) (toHC x) := by
      apply Subtype.ext
      change ι (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) x).val =
        (dτ ((1 : ℂ) ⊗ₜ[ℝ] X) (toHC x)).val
      rw [hHCπ.2.1 X x, hHCτ.2.1 X (toHC x)]
      exact (derivativeMap (hasLieDerivativeFrechet_of_mem x.property.2 X)).lieDerivativeFrechet_eq.symm
    have lieIntertwines (Y : R.complexLieAlgebra) (x : harishChandraSpace R π.toFrechet) :
        toHC (dπ Y x) = dτ Y (toHC x) := by
      induction Y using TensorProduct.inductionOn with
      | tmul z X =>
        have hz : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        simp only [hz, map_smul, LinearMap.smul_apply, realIntertwines]
      | add A B hA hB => simp only [map_add, LinearMap.add_apply, hA, hB]
    refine ⟨harishChandraKAction R π.toFrechet, dπ, hHCπ, fun z => ?_⟩
    apply LinearMap.ext
    intro x
    change envelopingAction dπ z.val x = _
    rw [Module.algebraMap_end_apply]
    apply toHC_injective
    rw [envelopingAction_intertwine dπ dτ toHC lieIntertwines, hχ z,
      Module.algebraMap_end_apply, map_smul]

end Langlands.RealReductive
