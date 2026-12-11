import Langlands.Representation.Archimedean.CoefficientClosure
import Langlands.Representation.Archimedean.UnitaryCommutant
import Langlands.Representation.Unitary.IrreducibleIntertwining

/-! # Coefficient closure of irreducible unitary actions -/

noncomputable section

open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

/-- Every bounded operator satisfies the finite linear relations among matrix coefficients
of a topologically irreducible unitary representation. -/
theorem mem_coefficientClosure_of_irreducible (ρ : G →* (E →L[ℂ] E))
    (hu : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y)
    (hirr : IsTopologicallyIrreducible ρ) (T : E →L[ℂ] E) :
    T ∈ coefficientClosure ρ := by
  classical
  intro J _ x y h
  let F := PiLp 2 (fun _ : J => E)
  let equiv : F ≃L[ℂ] (J → E) := PiLp.continuousLinearEquiv 2 ℂ _
  let diag (A : E →L[ℂ] E) : F →L[ℂ] F := equiv.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => A.comp (PiLp.proj 2 (fun _ : J => E) j))
  have hdiag (A : E →L[ℂ] E) (z : F) (i : J) : diag A z i = A (z i) := rfl
  let σ : Representation ℂ G F :=
    { toFun := fun g => (diag (ρ g)).toLinearMap
      map_one' := by
        apply LinearMap.ext
        intro z
        apply PiLp.ext
        intro i
        change diag (ρ 1) z i = z i
        rw [hdiag, map_one, one_apply_eq_self]
      map_mul' := by
        intro g g'
        apply LinearMap.ext
        intro z
        apply PiLp.ext
        intro i
        change diag (ρ (g * g')) z i = diag (ρ g) (diag (ρ g') z) i
        simp only [hdiag, map_mul, mul_apply_eq_comp] }
  have hσ (g : G) (z : F) : ‖σ g z‖ = ‖z‖ := by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, PiLp.inner_apply, PiLp.inner_apply]
    change Real.sqrt (∑ i, inner ℂ (diag (ρ g) z i) (diag (ρ g) z i)).re = _
    simp only [hdiag, hu]
    rfl
  let ξ : F := WithLp.toLp 2 x
  let η : F := WithLp.toLp 2 y
  let U := Submodule.span ℂ (Set.range fun g => σ g ξ)
  let W := U.topologicalClosure
  have hU (g : G) : U.map (σ g) ≤ U := by
    rw [Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    rw [← Module.End.mul_apply, ← map_mul]
    exact Submodule.subset_span (Set.mem_range_self (g * a))
  have hW (g : G) : ∀ z ∈ W, σ g z ∈ W := by
    intro z hz
    exact ((U.topologicalClosure_map (diag (ρ g))).trans
      (Submodule.topologicalClosure_mono (hU g))) (Submodule.mem_map_of_mem hz)
  let P := W.starProjection
  have hcomm (g : G) (z : F) : P (σ g z) = σ g (P z) :=
    Analysis.starProjection_map_of_invariant σ hσ W hW g z
  let single (j : J) : E →L[ℂ] F := equiv.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => if i = j then ContinuousLinearMap.id ℂ E else 0)
  have hsingle (j i : J) (z : E) : single j z i = if i = j then z else 0 := by
    change (if i = j then ContinuousLinearMap.id ℂ E else 0) z = _
    split_ifs <;> rfl
  have hsingle_diag (A : E →L[ℂ] E) (j : J) (z : E) :
      diag A (single j z) = single j (A z) := by
    apply PiLp.ext
    intro i
    by_cases hij : i = j <;> simp [hdiag, hsingle, hij]
  let B (i j : J) : E →L[ℂ] E :=
    (PiLp.proj 2 (fun _ : J => E) i).comp (P.comp (single j))
  have hB (i j : J) (z : E) : B i j z = P (single j z) i := rfl
  have hBcomm (i j : J) (g : G) : Commute (B i j) (ρ g) := by
    apply ContinuousLinearMap.ext
    intro z
    change B i j (ρ g z) = ρ g (B i j z)
    simp only [hB, ← hsingle_diag, show diag (ρ g) (single j z) = σ g (single j z) from rfl,
      hcomm]
    rfl
  choose c hc using fun i j => exists_eq_scalar_of_unitary_commute ρ hu hirr (B i j) (hBcomm i j)
  have hsum (z : F) : (∑ j, single j (z j)) = z := by
    apply PiLp.ext
    intro i
    change PiLp.proj (𝕜 := ℂ) 2 (fun _ : J => E) i (∑ j, single j (z j)) = z i
    rw [map_sum]
    change (∑ j, single j (z j) i) = z i
    simp [hsingle]
  have hP (z : F) (i : J) : P z i = ∑ j, c i j • z j := by
    conv_lhs => rw [← hsum z]
    change PiLp.proj (𝕜 := ℂ) 2 (fun _ : J => E) i (P (∑ j, single j (z j))) = _
    rw [map_sum, map_sum]
    change (∑ j, B i j (z j)) = _
    simp [hc]
  have hPT (z : F) : P (diag T z) = diag T (P z) := by
    apply PiLp.ext
    intro i
    simp only [hP, hdiag, map_sum, map_smul]
  have hξ : ξ ∈ W := Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨1, by change σ 1 ξ = ξ; rw [map_one]; rfl⟩)
  have hTξ : diag T ξ ∈ W := Submodule.starProjection_eq_self_iff.mp
    (by rw [hPT, Submodule.starProjection_eq_self_iff.mpr hξ])
  have hker : W ≤ (innerSL ℂ η).ker := by
    refine Submodule.topologicalClosure_minimal _ ?_ (innerSL ℂ η).isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    change inner ℂ η (σ g ξ) = 0
    rw [PiLp.inner_apply]
    exact h g
  have hzero := hker hTξ
  change inner ℂ η (diag T ξ) = 0 at hzero
  rw [PiLp.inner_apply] at hzero
  exact hzero

end Langlands.Archimedean
