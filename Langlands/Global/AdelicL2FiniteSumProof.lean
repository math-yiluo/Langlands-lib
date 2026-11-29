import Langlands.Global.AdelicL2FiniteSumStatement
import Langlands.TraceFormula.IsotypicTrace.OccurrenceHilbertSum

/-! # Projection and summation on adelic finite vectors -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Global

open Langlands.GroupScheme AdelicGroupPoints RestrictionSplitCentre

/-- The coordinates of a finite vector are finite vectors, and finite summation
is inverse to taking these coordinates. -/
theorem adelicL2FiniteSum : AdelicL2FiniteSumStatement.{u} := by
  classical
  intro F _ _ G _ _ hG K Index _ H R V hClosed hInvariant hOrthogonal C
  let (i : Index) : CompleteSpace (V i) := (hClosed i).completeSpace_coe
  let π := canonicalL2BoundedRightAction hG
  have hInner (g : AdelicGroupPoints F G) (x y : H) :
      inner ℂ (π g x) (π g y) = inner ℂ x y :=
    (show H →ₗᵢ[ℂ] H from ⟨(π g).toLinearMap, norm_canonicalL2RightAction hG g⟩).inner_map_map x y
  have hCommute (i : Index) (g : AdelicGroupPoints F G) (x : H) :
      (V i).starProjection (R g x) = R g ((V i).starProjection x) :=
    TraceFormula.IsotypicTrace.starProjection_commute π hInner (V i) g
      (hInvariant g i) (hInvariant g⁻¹ i) x
  have hFinite (i : Index) (x : H) (hx : x ∈ C) : (V i).starProjection x ∈ C := by
    obtain ⟨hCompact, L, hOpen, hFixed⟩ := (mem_canonicalL2FiniteSubmodule hG K x).mp hx
    refine (mem_canonicalL2FiniteSubmodule hG K _).mpr ⟨?_, L, hOpen, ?_⟩
    · let ρ : Representation ℂ (K.comap (ofInfinite F G).toMonoidHom) H :=
        (R.comp (ofInfinite F G).toMonoidHom).comp (K.comap (ofInfinite F G).toMonoidHom).subtype
      let T : ρ.IntertwiningMap ρ :=
        { toLinearMap := (V i).starProjection.toLinearMap
          isIntertwining' := by
            intro k
            apply LinearMap.ext
            intro w
            exact hCommute i (ofInfinite F G k.val) w }
      exact FiniteVectors.IsFiniteVector.map T hCompact
    · intro l hl
      change R (ofFinite F G l) ((V i).starProjection x) = (V i).starProjection x
      rw [← hCommute i, hFixed l hl]
  let S : Submodule ℂ H := (⨆ i, V i) ⊓ C
  let project (i : Index) : S →ₗ[ℂ] ↥(V i ⊓ C) :=
    ((V i).starProjection.toLinearMap.comp S.subtype).codRestrict (V i ⊓ C)
      fun x => ⟨(V i).starProjection_apply_mem x.val, hFinite i x.val x.property.2⟩
  let sumMap : ((i : Index) → ↥(V i ⊓ C)) →ₗ[ℂ] H :=
    ∑ i, (V i ⊓ C).subtype.comp (LinearMap.proj i)
  have hSum (y : (i : Index) → ↥(V i ⊓ C)) : sumMap y = ∑ i, (y i : H) := by
    simp [sumMap, LinearMap.sum_apply]
  let assemble : ((i : Index) → ↥(V i ⊓ C)) →ₗ[ℂ] S :=
    sumMap.codRestrict S fun y => by
      rw [hSum]
      exact ⟨Submodule.sum_mem _ fun i _ => le_iSup V i (y i).property.1,
        Submodule.sum_mem _ fun i _ => (y i).property.2⟩
  let e : S ≃ₗ[ℂ] ((i : Index) → ↥(V i ⊓ C)) :=
    { LinearMap.pi project with
      invFun := assemble
      left_inv := by
        intro x
        apply Subtype.ext
        change sumMap (fun i => project i x) = x.val
        rw [hSum]
        exact hOrthogonal.sum_projection_of_mem_iSup x.val x.property.1
      right_inv := by
        intro y
        funext i
        apply Subtype.ext
        change (V i).starProjection (sumMap y) = (y i : H)
        rw [hSum, map_sum]
        refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hji => ?_).trans
          (Submodule.starProjection_eq_self_iff.mpr (y i).property.1)
        exact (Submodule.starProjection_apply_eq_zero_iff (V i)).mpr
          ((hOrthogonal.isOrtho hji).le (y j).property.1) }
  exact ⟨e, fun _ _ => rfl, hSum⟩

end Langlands.Global
