import Langlands.Endoscopy.GeometricTransfer.ArchParameter
import Langlands.Endoscopy.GeometricTransfer.ArchProductMatching

/-! # Invariant parameters on a disjoint union of orbital spaces -/

noncomputable section
open Set Filter Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchOrbital.Family
open SimultaneousTransfer
universe u v w
variable {ι : Type} (A : ι → ArchOrbital.{u,v,w}) (m : HaarFrame.{u})
  (S : Set (Σ i, (A i).X))

/-- Combine the cutoff criteria without requiring the same neighborhoods on
all components. -/
theorem cutoffs (L : ∀ i, Filter (A i).tests.Index)
    (h : ∀ i, (A i).Cutoffs (Sigma.mk (β := fun i => (A i).X) i ⁻¹' S) (L i)) :
    (family A m).Cutoffs S (indices A L) where
  avoids f hf := by
    have ha := (away A m S f).mp hf
    exact eventually_iSup.mpr fun i => eventually_map.mpr ((h i).avoids _ (ha i))
  cut U hU := by
    have hu : ∀ i, Sigma.mk (β := fun i => (A i).tests.Index) i ⁻¹' U ∈ L i :=
      fun i => mem_map.mp (Filter.mem_iSup.mp hU i)
    choose a b ha hb hm using fun i => (h i).cut _ (hu i)
    refine ⟨fun x => a x.1 x.2, fun j => b j.1 j.2, ?_, ?_, ?_⟩
    · rintro ⟨i, x⟩ hx
      change ∀ᶠ y : Σ i, (A i).X in 𝓝 (Sigma.mk i x), a y.1 y.2 = 1
      have he : map (Sigma.mk (β := fun i => (A i).X) i) (𝓝 x) = 𝓝 ⟨i, x⟩ :=
        isOpenMap_sigmaMk.map_nhds_eq continuous_sigmaMk.continuousAt
      erw [← he, eventually_map]
      exact ha i x hx
    · rintro ⟨i, j⟩ hj
      exact hb i hj
    · intro f
      change (∀ i, (A i).tests.Test) at f
      choose g hg he using fun i => hm i (f i)
      exact ⟨g, fun x => hg x.1 x.2, fun j => he j.1 j.2⟩

variable {P : Type*} (r : ∀ i, (A i).tests.Index → P)

/-- Regular parameter on the union, in the common parameter space. -/
def parameter (x : Σ i, (A i).tests.Index) : P := r x.1 x.2

variable [Finite ι]

theorem indices_comap (L : Filter P) :
    indices A (fun i => comap (r i) L) = comap (parameter A r) L := by
  ext U
  change (∀ᶠ j in indices A (fun i => comap (r i) L), j ∈ U) ↔
    (∀ᶠ j in comap (parameter A r) L, j ∈ U)
  simp only [indices, eventually_iSup, eventually_map, eventually_comap, ← eventually_all]
  constructor
  · intro h
    filter_upwards [h] with p hp j hj
    exact hp j.1 j.2 hj
  · intro h
    filter_upwards [h] with p hp i j hj
    exact hp ⟨i, j⟩ hj

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem smoothParameter
    (h : ∀ i, (A i).SmoothParameter (Sigma.mk (β := fun i => (A i).X) i ⁻¹' S) (r i)) :
    (family A m).SmoothParameter S (parameter A r) where
  cut := by
    erw [← indices_comap A r (𝓝 0)]
    exact cutoffs A m S _ fun i => (h i).cut
  multiply b hb x := by
    choose y hy using fun i => (h i).multiply b hb (equiv A m x i)
    refine ⟨(equiv A m).symm y, ?_⟩
    rintro ⟨i, j⟩
    rw [eval, eval, ContinuousLinearEquiv.apply_symm_apply]
    exact hy i j

end Langlands.Endoscopy.GeometricTransfer.ArchOrbital.Family
