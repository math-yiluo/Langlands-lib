import Langlands.Representation.CuspidalInduction.SignFlat

/-! A starting point can be chosen to separate all crossing times
except coincidences forced by the restricted affine functionals. -/
noncomputable section
namespace CuspidalInduction.CutSpace
open Langlands.Geometry.Building.AffineRootSystem Filter Topology AffineMap
variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    {Ψ : Set (P →ᵃ[ℝ] ℝ)} {x : P}

omit [FiniteDimensional ℝ V] in
theorem misses_dense (f : V →ᵃ[ℝ] ℝ) (non : ∃ z, f z ≠ 0) :
    Dense {v | f v ≠ 0} := by
  obtain ⟨z,hz⟩ := non
  intro v
  by_cases h : f v = 0
  · have lim : Tendsto (fun t : ℝ => lineMap v z t) (𝓝[>] 0) (𝓝 v) := by
      simpa only [lineMap_apply_zero] using
        ((lineMap_continuous (p := v) (q := z)).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto lim
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    rw [apply_lineMap,h,lineMap_apply_ring',sub_zero,add_zero]
    exact mul_ne_zero (show (0:ℝ) < t from ht).ne' hz
  exact subset_closure h

theorem avoid_countably {I : Type*} [Countable I] (f : I → V →ᵃ[ℝ] ℝ)
    {U : Set V} (hu : U ∈ 𝓝 (0:V)) :
    ∃ v ∈ U, ∀ i, f i v = 0 → ∀ w, f i w = 0 := by
  let K := {i : I // ∃ w, f i w ≠ 0}
  let B := fun i : K => {v | f i.val v ≠ 0}
  have op (i : K) : IsOpen (B i) :=
    isOpen_ne_fun (f i.val).continuous_of_finiteDimensional continuous_const
  have dense (i : K) : Dense (B i) := misses_dense _ i.property
  have all := dense_iInter_of_isOpen op dense
  obtain ⟨v,hv,mem⟩ := mem_closure_iff_nhds.mp (all 0) _ hu
  refine ⟨v,hv,fun i e w => ?_⟩
  by_contra bad
  exact Set.mem_iInter.mp mem ⟨i,w,bad⟩ e

end CuspidalInduction.CutSpace
