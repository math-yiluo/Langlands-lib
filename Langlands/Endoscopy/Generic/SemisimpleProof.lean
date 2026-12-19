import Langlands.Endoscopy.Generic.MatrixPath

noncomputable section
namespace Langlands.Endoscopy.Generic

universe u s

theorem semisimple : SemisimpleStatement.{u,s} := by
  intro k W _ _ P S _ C alg a
  obtain ⟨x, hx⟩ := C.onto a
  obtain ⟨f, hf, h₁, hs, heq, hcomm⟩ := Jordan.path x.val
  have hmem (t : ℂ) : f t ∈ P.centralizer := by
    constructor
    · apply alg
      intro p hp
      exact heq p (fun m => hp _ (P.L.dual.pow_mem x.property.1 m)) t
    · apply Subgroup.mem_centralizer_iff.mpr
      intro z hz
      exact hcomm z (Subgroup.mem_centralizer_iff.mp x.property.2 z hz) t
  let g : ℂ → P.centralizer := fun t => ⟨f t, hmem t⟩
  have hg : Continuous g := hf.subtype_mk _
  have hg₁ : g 1 = x := Subtype.ext h₁
  have hconnected := isPreconnected_range (hg.mul (continuous_const (y := x⁻¹)))
  have h₀ : g 0 * x⁻¹ ∈ connectedComponent (1 : P.centralizer) :=
    hconnected.subset_connectedComponent ⟨1, by simp [hg₁]⟩ ⟨0, rfl⟩
  refine ⟨g 0, ?_, hs⟩
  have hk : C.proj (g 0 * x⁻¹) = 1 := by
    rw [C.kernel]
    refine ⟨_, h₀, ?_⟩
    rw [mul_inv_cancel]
    exact Subgroup.one_mem _
  rw [map_mul, map_inv, hx, mul_inv_eq_one] at hk
  exact hk

end Langlands.Endoscopy.Generic
