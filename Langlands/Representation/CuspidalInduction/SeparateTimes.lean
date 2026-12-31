import Langlands.Representation.CuspidalInduction.AvoidWalls
import Langlands.Representation.CuspidalInduction.CofinalTimes

/-! For an arbitrary fixed travel direction choose the start in the
same open cell. A simultaneous crossing then forces proportionality
on the entire translation space of the plane. -/
noncomputable section
namespace CuspidalInduction.CutSpace
open Langlands.Geometry.Building.AffineRootSystem Filter Topology AffineMap
variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    {Ψ : Set (P →ᵃ[ℝ] ℝ)} {x : P}

def Separated (Ψ : Set (P →ᵃ[ℝ] ℝ)) (x : P) (d : V) : Prop :=
  ∀ f ∈ Ψ, ∀ g ∈ Ψ, g.linear d * f x = f.linear d * g x →
    ∀ w ∈ vectorSpan ℝ (facet Ψ x), g.linear d * f.linear w = f.linear d * g.linear w

theorem separate (near : ∀ᶠ z in 𝓝 x, x ∈ facetClosure Ψ z)
    (count : Ψ.Countable) (d : V) :
    ∃ a ∈ facet Ψ x, Separated Ψ a d := by
  let S := vectorSpan ℝ (facet Ψ x)
  let j := (AffineEquiv.vaddConst ℝ x).toAffineMap.comp S.subtype.toAffineMap
  have proj (v : S) : j v = v.val +ᵥ x := rfl
  have lim : Tendsto j (𝓝 0) (𝓝 x) := by
    have e : j 0 = x := by rw [proj,Submodule.coe_zero,zero_vadd]
    simpa only [e] using j.continuous_of_finiteDimensional.tendsto 0
  let F (i : Ψ × Ψ) : S →ᵃ[ℝ] ℝ :=
    (i.2.val.linear d) • (i.1.val.comp j) - (i.1.val.linear d) • (i.2.val.comp j)
  let _ : Countable Ψ := count
  obtain ⟨v,hv,ok⟩ := avoid_countably F (U := {v | x ∈ facetClosure Ψ (j v)}) (lim.eventually near)
  have a : j v ∈ facet Ψ x := by
    intro f hf
    rcases hv f hf with h|h
    · have z := LinearMap.mem_ker.mp (span_wall f hf (sign_eq_zero_iff.mp h) v.property)
      rw [proj,AffineMap.map_vadd,z,zero_vadd]
    exact h
  refine ⟨j v,a,?_⟩
  intro f hf g hg e w hw
  rw [facet_eq_of_mem a] at hw
  have zero := ok (⟨f,hf⟩,⟨g,hg⟩) (sub_eq_zero.mpr e)
  have all (u : S) : g.linear d * f (u.val +ᵥ x) - f.linear d * g (u.val +ᵥ x) = 0 := zero u
  have t := all ⟨w,hw⟩
  have p := all 0
  rw [Submodule.coe_zero,zero_vadd] at p
  change g.linear d * f (w +ᵥ x) - f.linear d * g (w +ᵥ x) = 0 at t
  rw [AffineMap.map_vadd,AffineMap.map_vadd,vadd_eq_add,vadd_eq_add] at t
  linarith

end CuspidalInduction.CutSpace
