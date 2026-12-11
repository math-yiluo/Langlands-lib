import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Global inverses for maps equivariant under contractions -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

set_option autoImplicit false

namespace Langlands.Analysis

variable {T E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Equivariance for two families of invertible linear maps that send each
fixed vector to zero along the parameter filter. -/
def IsEquivariantUnderContractions (l : Filter T) (a : T → E ≃L[ℝ] E)
    (b : T → F ≃L[ℝ] F) (f : E → F) : Prop :=
  (∀ x, Tendsto (fun t ↦ a t x) l (𝓝 0)) ∧
    (∀ y, Tendsto (fun t ↦ b t y) l (𝓝 0)) ∧
    ∀ t x, f (a t x) = b t (f x)

/-- An equivariant map for contracting families is a global smooth
diffeomorphism if its derivative at zero is invertible. -/
theorem exists_homeomorph_of_equivariantUnderContractions [CompleteSpace E]
    {l : Filter T} [NeBot l] {a : T → E ≃L[ℝ] E} {b : T → F ≃L[ℝ] F}
    {f : E → F} (h : IsEquivariantUnderContractions l a b f)
    (hf : ContDiff ℝ ∞ f) (hf₀ : f 0 = 0)
    (L : E ≃L[ℝ] F) (hd : HasFDerivAt f (L : E →L[ℝ] F) 0) :
    ∃ e : E ≃ₜ F, ⇑e = f ∧ ContDiff ℝ ∞ e.symm := by
  obtain ⟨ha, hb, hmap⟩ := h
  let e₀ := hf.contDiffAt.toOpenPartialHomeomorph f hd (by simp)
  let U := (fderiv ℝ f) ⁻¹' {D | ContinuousLinearMap.IsInvertible D}
  have hU : IsOpen U := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (hf.continuous_fderiv (by simp))
  let e := e₀.restrOpen U hU
  have he : ⇑e = f := rfl
  have hu : (0 : E) ∈ U := by
    change (fderiv ℝ f 0).IsInvertible
    rw [hd.fderiv]
    exact ⟨L, rfl⟩
  have hs : (0 : E) ∈ e.source :=
    ⟨hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp), hu⟩
  have ht : (0 : F) ∈ e.target := by
    have h := e.map_source hs
    rwa [he, hf₀] at h
  have hsource (x : E) : ∀ᶠ t in l, a t x ∈ e.source :=
    ha x (e.open_source.mem_nhds hs)
  have htarget (y : F) : ∀ᶠ t in l, b t y ∈ e.target :=
    hb y (e.open_target.mem_nhds ht)
  have hi : Function.Injective f := by
    intro x y hxy
    obtain ⟨t, htx, hty⟩ := ((hsource x).and (hsource y)).exists
    apply (a t).injective
    apply e.injOn htx hty
    simp only [he, hmap, hxy]
  have hinv (t : T) (y : F) (hy : b t y ∈ e.target) :
      f ((a t).symm (e.symm (b t y))) = y := by
    apply (b t).injective
    rw [← hmap, (a t).apply_symm_apply, ← he, e.right_inv hy]
  have hs' : Function.Surjective f := by
    intro y
    obtain ⟨t, hy⟩ := (htarget y).exists
    exact ⟨(a t).symm (e.symm (b t y)), hinv t y hy⟩
  let g := Equiv.ofBijective f ⟨hi, hs'⟩
  have hg (y : F) : f (g.symm y) = y := g.apply_symm_apply y
  have hSmooth : ContDiff ℝ ∞ g.symm := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    obtain ⟨t, hy⟩ := (htarget y).exists
    obtain ⟨D, hD⟩ := (e.map_target hy).2
    have hder : HasFDerivAt e (D : E →L[ℝ] F) (e.symm (b t y)) := by
      rw [he]
      exact ((hf.differentiable (by simp) _).hasFDerivAt).congr_fderiv hD.symm
    have hfAt : ContDiffAt ℝ ∞ e (e.symm (b t y)) := he ▸ hf.contDiffAt
    have hloc := e.contDiffAt_symm hy hder hfAt
    have hconj := (a t).symm.contDiff.contDiffAt.comp y
      (hloc.comp y (b t).contDiff.contDiffAt)
    apply hconj.congr_of_eventuallyEq
    filter_upwards [((b t).continuous.continuousAt.tendsto)
      (e.open_target.mem_nhds hy)] with v hv
    exact hi ((hg v).trans (hinv t v hv).symm)
  exact ⟨⟨g, hf.continuous, hSmooth.continuous⟩, rfl, hSmooth⟩

end Langlands.Analysis
