import Langlands.Representation.Archimedean.CoverSchwartzSpace
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-! # The initial topology of the cover Schwartz space -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean

open Langlands.RealReductive MeasureTheory
open scoped Topology

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] (p : E →* G)
  [MeasurableSpace E] (μ : Measure E)

local notation "Dir" => R.lieAlgebra ⊕ R.lieAlgebra
local notation "Γ" => coverLeftRightOneParameter R p
local notation "S" => CoverSchwartzSpace R p μ

/-- Every compatible family of orbit derivatives computes the same weighted
Schwartz coordinate. -/
theorem coverSchwartzDerivative_eq_toLp (f : S) (D : List Dir → E × E → ℂ)
    (h₀ : D [] = coverLeftRightOrbit f.val)
    (hd : ∀ i w z, HasDerivAt (fun t : ℝ => D w (z * Γ i (Multiplicative.ofAdd t)))
      (D (i :: w) z) 0)
    (w : List Dir) (m : ℕ) (hL : MemLp (coverWeightedDerivative R p m (D w)) 1 μ) :
    coverSchwartzDerivative R p μ w m f = hL.toLp _ := by
  have h (w' : List Dir) : iteratedRightDerivative Γ w' (coverLeftRightOrbit f.val) = D w' := by
    induction w' with
    | nil => exact h₀.symm
    | cons i w' ih =>
        rw [iteratedRightDerivative, ih]
        funext z
        exact (hd i w' z).deriv
  have hL' : MemLp (coverWeightedDerivative R p m
      (iteratedRightDerivative Γ w (coverLeftRightOrbit f.val))) 1 μ := by
    rw [h w]
    exact hL
  change hL'.toLp _ = hL.toLp _
  exact MemLp.toLp_congr hL' hL (by rw [h w])

/-- Continuity into the cover Schwartz space is equivalent to continuity in
each weighted mixed derivative `L¹` coordinate. -/
theorem continuous_into_coverSchwartzSpace_iff {X : Type*} [TopologicalSpace X] (F : X → S) :
    Continuous F ↔ ∀ w m, Continuous (fun x => coverSchwartzDerivative R p μ w m (F x)) := by
  change Continuous[_, ⨅ w : List Dir, ⨅ m : ℕ,
    TopologicalSpace.induced (coverSchwartzDerivative R p μ w m) inferInstance] F ↔ _
  simp only [continuous_iInf_rng, continuous_induced_rng, Function.comp_def]

/-- Each weighted derivative coordinate of the cover Schwartz space is a
continuous complex-linear map into `L¹`. -/
def coverSchwartzDerivativeCLM (w : List Dir) (m : ℕ) : S →L[ℂ] Lp ℂ 1 μ where
  toFun := coverSchwartzDerivative R p μ w m
  map_add' f g := by
    obtain ⟨Df, hf₀, _, hdf, hfL⟩ := f.property
    obtain ⟨Dg, hg₀, _, hdg, hgL⟩ := g.property
    have hsum : MemLp (coverWeightedDerivative R p m (Df w + Dg w)) 1 μ := by
      rw [map_add]
      exact (hfL w m).add (hgL w m)
    rw [coverSchwartzDerivative_eq_toLp R p μ f Df hf₀ hdf w m (hfL w m),
      coverSchwartzDerivative_eq_toLp R p μ g Dg hg₀ hdg w m (hgL w m),
      coverSchwartzDerivative_eq_toLp R p μ (f + g) (fun u => Df u + Dg u)
        (by rw [hf₀, hg₀]; rfl) (fun i u z => (hdf i u z).add (hdg i u z)) w m hsum]
    rw [← MemLp.toLp_add (hfL w m) (hgL w m)]
    exact MemLp.toLp_congr _ _ (by rw [map_add])
  map_smul' c f := by
    obtain ⟨Df, hf₀, _, hdf, hfL⟩ := f.property
    have hsmul : MemLp (coverWeightedDerivative R p m (c • Df w)) 1 μ := by
      rw [map_smul]
      exact (hfL w m).const_smul c
    rw [coverSchwartzDerivative_eq_toLp R p μ f Df hf₀ hdf w m (hfL w m),
      coverSchwartzDerivative_eq_toLp R p μ (c • f) (fun u => c • Df u)
        (by rw [hf₀]; rfl) (fun i u z => (hdf i u z).const_smul c) w m hsmul]
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul c (hfL w m)]
    exact MemLp.toLp_congr _ _ (by rw [map_smul])
  cont := (continuous_into_coverSchwartzSpace_iff R p μ id).1 continuous_id w m

instance : IsTopologicalAddGroup S where
  continuous_add := by
    apply (continuous_into_coverSchwartzSpace_iff R p μ _).2
    intro w m
    let d := coverSchwartzDerivativeCLM R p μ w m
    change Continuous (fun z : S × S => d (z.1 + z.2))
    simp only [map_add]
    exact (d.continuous.comp continuous_fst).add (d.continuous.comp continuous_snd)
  continuous_neg := by
    apply (continuous_into_coverSchwartzSpace_iff R p μ _).2
    intro w m
    let d := coverSchwartzDerivativeCLM R p μ w m
    change Continuous (fun z : S => d (-z))
    simp only [map_neg]
    exact d.continuous.neg

instance : ContinuousSMul ℂ S where
  continuous_smul := by
    apply (continuous_into_coverSchwartzSpace_iff R p μ _).2
    intro w m
    let d := coverSchwartzDerivativeCLM R p μ w m
    change Continuous (fun z : ℂ × S => d (z.1 • z.2))
    simp only [map_smul]
    exact continuous_fst.smul (d.continuous.comp continuous_snd)

end Langlands.Archimedean
