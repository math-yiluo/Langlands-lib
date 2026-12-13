import Langlands.Analysis.Meromorphic.KernelInvariantLineRestriction

/-! # Values of a kernel-invariant meromorphic restriction -/

noncomputable section

set_option autoImplicit false

open Filter Set
open scoped Manifold Topology

namespace Langlands.Analysis.Meromorphic

/-- Values on the holomorphic domain of a meromorphic function descend to its
normal-form restriction along a section of the linear functional. -/
theorem normalFormLineRestriction_eq_of_mem
    {m : ℕ} {f : (Fin m → ℂ) → ℂ} {D : Set (Fin m → ℂ)} {v : Fin m → ℂ}
    (hf : IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ) f D)
    (ℓ : (Fin m → ℂ) →ₗ[ℂ] ℂ) (hv : ℓ v = 1)
    (hpatch : ∀ u, ℓ u = 0 → ∃ O : Set (Fin m → ℂ), IsOpen O ∧ O.Nonempty ∧
      ∀ x ∈ O, x ∈ D → x + u ∈ D → f (x + u) = f x)
    {ν : Fin m → ℂ} (hν : ν ∈ D) :
    AnalyticAt ℂ (normalFormLineRestriction f D v) (ℓ ν) ∧
      normalFormLineRestriction f D v (ℓ ν) = f ν := by
  have hmer := meromorphic_regularizedLineRestriction_of_kernel_invariant_on_open
    hf ℓ (hv.trans_ne one_ne_zero) hpatch
  let u := ν - (ℓ ν) • v
  have hu : ℓ u = 0 := by simp [u, hv]
  have hνu : (ℓ ν) • v + u = ν := by
    dsimp [u]
    abel
  obtain ⟨O, hO, hOne, hp⟩ := hpatch u hu
  let W := (fun x => x + u) ⁻¹' D
  have htrans : Differentiable ℂ (fun x => x + u) := differentiable_id.add_const u
  have hW : IsOpen W := hf.1.preimage htrans.continuous
  have hz : (ℓ ν) • v ∈ W := by
    change (ℓ ν) • v + u ∈ D
    rwa [hνu]
  have hdiff : DifferentiableOn ℂ (fun x => f (x + u)) W :=
    (isHolomorphicOn_iff_differentiableOn_scalar.mp hf.2.2.1).comp
      htrans.differentiableOn (mapsTo_preimage _ _)
  have heq : EqOn f (fun x => f (x + u)) (W ∩ D) := fun x hx =>
    ((hf.comp_add_const u).eq_of_eqOn_isOpen hf hO hOne
      (fun y hy hyu hyD => hp y hy hyD hyu) x hx.1 hx.2).symm
  have hvalue :=
    analyticAt_normalFormLineRestriction_of_local_eqOn hf.2.1 hmer hW hz hdiff heq
  simpa only [hνu] using hvalue

/-- A limit of a meromorphic function times a scalar multiplier on its dense
holomorphy domain descends to the normal-form restriction along a section of `ℓ`. -/
theorem tendsto_mul_normalFormLineRestriction_of_tendsto
    {m : ℕ} {f : (Fin m → ℂ) → ℂ} {D : Set (Fin m → ℂ)} {v : Fin m → ℂ}
    (hf : IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ) f D)
    (ℓ : (Fin m → ℂ) →ₗ[ℂ] ℂ) (hv : ℓ v = 1)
    (hpatch : ∀ u, ℓ u = 0 → ∃ O : Set (Fin m → ℂ), IsOpen O ∧ O.Nonempty ∧
      ∀ x ∈ O, x ∈ D → x + u ∈ D → f (x + u) = f x)
    {b : ℂ → ℂ} {z₀ C : ℂ} (hb : MeromorphicAt b z₀)
    (hlim : Tendsto (fun ν => b (ℓ ν) * f ν) (𝓝[D] (z₀ • v)) (𝓝 C)) :
    Tendsto (fun z => b z * normalFormLineRestriction f D v z) (𝓝[≠] z₀) (𝓝 C) := by
  let F := normalFormLineRestriction f D v
  have hF : MeromorphicAt F z₀ :=
    (normalFormLineRestriction_meromorphicNFOn (f := f) (D := D) (v := v)
      (mem_univ z₀)).meromorphicAt
  have hℓ (z : ℂ) : ℓ (z • v) = z := by simp [hv]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨O, hOo, h₀O, hO⟩ := mem_nhdsWithin.mp
    (Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε))
  have hline : Continuous (fun z : ℂ => z • v) := continuous_id.smul continuous_const
  filter_upwards [(hb.mul hF).eventually_analyticAt,
    nhdsWithin_le_nhds ((hOo.preimage hline).mem_nhds h₀O)] with z hz hOz
  have hc : ContinuousAt (fun ν => dist (b (ℓ ν) * F (ℓ ν)) C) (z • v) := by
    have hz' : ContinuousAt (fun t => b t * F t) (ℓ (z • v)) := by
      rw [hℓ]
      exact hz.continuousAt
    have hcomp := hz'.comp (ℓ.toContinuousLinearMap.continuous.continuousAt (x := z • v))
    exact hcomp.dist continuousAt_const
  have hbound := ContinuousWithinAt.closure_le (hf.2.1.open_subset_closure_inter hOo hOz)
    hc.continuousWithinAt (continuousWithinAt_const (b := ε / 2)) fun ν hν => by
      rw [show F (ℓ ν) = f ν from (normalFormLineRestriction_eq_of_mem hf ℓ hv hpatch hν.2).2]
      exact (show dist (b (ℓ ν) * f ν) C < ε / 2 from hO hν).le
  simpa only [hℓ] using hbound.trans_lt (half_lt_self hε)

/-- A continuous surjection sends the part of a dense set over an open set to
a dense subset of that open set. -/
theorem subset_closure_image_inter_preimage_of_dense
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {D : Set X} {H : Set Y}
    {p : X → Y} (hD : Dense D) (hH : IsOpen H) (hp : Continuous p)
    (hsurj : Function.Surjective p) :
    H ⊆ closure (p '' (p ⁻¹' H ∩ D)) := by
  intro y hy
  obtain ⟨x, rfl⟩ := hsurj y
  exact image_closure_subset_closure_image hp
    ⟨x, (hH.preimage hp).inter_closure ⟨hy, hD x⟩, rfl⟩

end Langlands.Analysis.Meromorphic
