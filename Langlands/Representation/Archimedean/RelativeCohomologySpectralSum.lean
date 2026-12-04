import Langlands.Representation.Archimedean.RelativeCohomologyMaps
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Spectral inclusions and projections on finite-dimensional relative cohomology -/

noncomputable section

open scoped DirectSum

set_option autoImplicit false

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

private def directSumEquivOfProjections
    {J : Type*} {H : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]
    {Hj : J → Type*} [∀ j, AddCommGroup (Hj j)] [∀ j, Module ℂ (Hj j)]
    (inclusion : ∀ j, Hj j →ₗ[ℂ] H) (projection : ∀ j, H →ₗ[ℂ] Hj j)
    (hretract : ∀ j, (projection j).comp (inclusion j) = LinearMap.id)
    (horthogonal : ∀ j k, j ≠ k → (projection j).comp (inclusion k) = 0)
    (hseparate : ∀ x : H, (∀ j, projection j x = 0) → x = 0) :
    H ≃ₗ[ℂ] (⨁ j, Hj j) := by
  classical
  let includeAll := DirectSum.toModule ℂ J H inclusion
  have hcoordinate (j : J) : (projection j).comp includeAll = DirectSum.component ℂ J Hj j := by
    apply DirectSum.linearMap_ext
    intro k
    apply LinearMap.ext
    intro y
    simp only [LinearMap.comp_apply, includeAll, DirectSum.toModule_lof]
    by_cases h : k = j
    · subst k
      simpa only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.component.lof_self] using
        LinearMap.congr_fun (hretract j) y
    · rw [DirectSum.component.of, dite_eq_right h]
      exact LinearMap.congr_fun (horthogonal j k (Ne.symm h)) y
  have hprojection (j : J) (x : ⨁ j, Hj j) : projection j (includeAll x) = x j :=
    LinearMap.congr_fun (hcoordinate j) x
  have hinjective : Function.Injective includeAll := by
    intro x y he
    exact DFinsupp.ext fun j => by rw [← hprojection j x, he, hprojection]
  have : Module.Finite ℂ (⨁ j, Hj j) := FiniteDimensional.of_injective includeAll hinjective
  have hsurjective : Function.Surjective includeAll := by
    obtain ⟨generators, hfinite, hspan⟩ := Submodule.fg_def.mp
      (Module.finite_def.mp (inferInstance : Module.Finite ℂ (⨁ j, Hj j)))
    let indices : Finset J := hfinite.toFinset.biUnion fun v => v.support
    have houtside (j : J) (hj : j ∉ indices) (v : ⨁ j, Hj j) : v j = 0 := by
      have hle : Submodule.span ℂ generators ≤ LinearMap.ker (DirectSum.component ℂ J Hj j) := by
        apply Submodule.span_le.mpr
        intro w hw
        apply LinearMap.mem_ker.mpr
        exact DFinsupp.notMem_support_iff.mp fun h =>
          hj (Finset.mem_biUnion.mpr ⟨w, hfinite.mem_toFinset.mpr hw, h⟩)
      have hv : v ∈ Submodule.span ℂ generators := by
        rw [hspan]
        exact Submodule.mem_top
      exact LinearMap.mem_ker.mp (hle hv)
    intro x
    let y := DirectSum.mk Hj indices fun j => projection j.val x
    refine ⟨y, sub_eq_zero.mp (hseparate _ ?_)⟩
    intro j
    rw [map_sub, hprojection, sub_eq_zero]
    by_cases hj : j ∈ indices
    · exact DirectSum.mk_apply_of_mem hj
    · rw [houtside j hj y]
      simpa only [DirectSum.lof_apply] using
        (houtside j hj (DirectSum.lof ℂ J Hj j (projection j x))).symm
  exact (LinearEquiv.ofBijective includeAll ⟨hinjective, hsurjective⟩).symm

variable {K L V : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V]
    (P : HarishChandraPair K L) {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}
    {J : Type*} {Vj : J → Type*} [∀ j, AddCommGroup (Vj j)] [∀ j, Module ℂ (Vj j)]
    {ρj : ∀ j, Representation ℂ K (Vj j)} {πj : ∀ j, L →ₗ⁅ℂ⁆ Module.End ℂ (Vj j)}

/-- Coefficient inclusions and orthogonal retractions give a direct sum decomposition
when the induced projections separate finite-dimensional relative cohomology. -/
def cohomologyEquivDirectSumOfProjections (q : ℕ) [Module.Finite ℂ (P.cohomology ρ π q)]
    (inclusion : ∀ j, coefficientIntertwiners (ρj j) (πj j) ρ π)
    (projection : ∀ j, coefficientIntertwiners ρ π (ρj j) (πj j))
    (hretract : ∀ j, (projection j).1.comp (inclusion j).1 = LinearMap.id)
    (horthogonal : ∀ j k, j ≠ k → (projection j).1.comp (inclusion k).1 = 0)
    (hseparate : ∀ x : P.cohomology ρ π q,
      (∀ j, P.cohomologyMap (projection j) q x = 0) → x = 0) :
    P.cohomology ρ π q ≃ₗ[ℂ] (⨁ j, P.cohomology (ρj j) (πj j) q) := by
  refine directSumEquivOfProjections (H := P.cohomology ρ π q)
    (Hj := fun j => P.cohomology (ρj j) (πj j) q)
    (fun j => P.cohomologyMap (inclusion j) q)
    (fun j => P.cohomologyMap (projection j) q) ?_ ?_ hseparate
  · intro j
    rw [← cohomologyMap_comp]
    have he : coefficientIntertwinersComp (inclusion j) (projection j) =
        coefficientIntertwinersId (ρj j) (πj j) := Subtype.ext (hretract j)
    rw [he, cohomologyMap_id]
  · intro j k hjk
    rw [← cohomologyMap_comp]
    have he : coefficientIntertwinersComp (inclusion k) (projection j) = 0 :=
      Subtype.ext (horthogonal j k hjk)
    rw [he]
    exact (P.cohomologyMapLinear q).map_zero

end Langlands.Archimedean.HarishChandraPair
