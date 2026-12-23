import Langlands.Stabilization.Ordinary.Spectral.RowInterpolation
import Mathlib.LinearAlgebra.Projection

/-! # Interpolation with two subspace constraints -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Langlands.Stabilization.Ordinary.Spectral

open Function

namespace Interpolation

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  {D : Set ((E →ₗ[ℂ] ℂ) × E)} {e : E →ₗ[ℂ] E} {X C N : Submodule ℂ E}

/-- The two subspaces of a height piece can be exchanged by `eL`. -/
def Crosses (D : Set ((E →ₗ[ℂ] ℂ) × E)) (e : E →ₗ[ℂ] E)
    (X C N : Submodule ℂ E) : Prop :=
  C ≤ X ∧ N ≤ X ∧ (∀ x, e x ∈ X) ∧
    ∀ L : E →ₗ[ℂ] E, (∀ d ∈ D, d.1 (L d.2) = 0) →
      (∀ x ∈ X, e (L x) ∈ C ⊔ N) ∧ (∀ x ∈ C, e (L x) ∈ N) ∧
      (∀ x ∈ N, e (L x) ∈ C) ∧ (∀ x ∈ C ⊓ N, e (L x) = 0)

private theorem projection (C N : Submodule ℂ E) :
    ∃ u : E →ₗ[ℂ] E, (∀ x, u x ∈ C) ∧ (∀ x ∈ C, u x = x) ∧ ∀ x ∈ N, u x ∈ N := by
  obtain ⟨H, hH⟩ := (C ⊓ N).exists_isCompl
  have hd : Disjoint (H ⊓ N) C := by
    rw [disjoint_iff, inf_assoc, inf_comm N C]
    exact hH.symm.inf_eq_bot
  obtain ⟨B, hB, hb⟩ := hd.exists_isCompl
  refine ⟨C.projection B hb.symm, fun x => (C.projectionOnto B hb.symm x).property,
    fun _ hx => Submodule.projection_apply_of_mem_left hb.symm hx, ?_⟩
  intro x hx
  let y := (C ⊓ N).projection H hH x
  have hy : y ∈ C ⊓ N := ((C ⊓ N).projectionOnto H hH x).property
  have hx' : x - y ∈ H := by
    have he : y + H.projection _ hH.symm x = x :=
      Submodule.projection_add_projection_eq_self hH x
    rw [show x - y = H.projection _ hH.symm x from sub_eq_iff_eq_add'.mpr he.symm]
    exact (H.projectionOnto _ hH.symm x).property
  have hz := Submodule.projection_apply_of_mem_right hb.symm (hB ⟨hx', N.sub_mem hx hy.2⟩)
  rw [map_sub, Submodule.projection_apply_of_mem_left hb.symm hy.1, sub_eq_zero] at hz
  exact hz.symm ▸ hy.2

/-- Split into two operators satisfying the trace criterion. The projection
onto `C` must preserve `N` so that the two resulting composites have cube zero. -/
theorem Crosses.split (h : Crosses D e X C N) :
    ∃ u : Bool → E →ₗ[ℂ] E, (∀ i, Criterion D (u i)) ∧ ∀ x, ∑ i, u i x = e x := by
  obtain ⟨hc, _, he, hL⟩ := h
  obtain ⟨p, hp, hpc, hpn⟩ := projection C N
  let q := (LinearMap.id : E →ₗ[ℂ] E) - p
  have hq (x : E) (hx : x ∈ X) : q x ∈ X := X.sub_mem hx (hc (hp x))
  have hqc (x : E) (hx : x ∈ C) : q x = 0 := sub_eq_zero.mpr (hpc x hx).symm
  have hqn (x : E) (hx : x ∈ C ⊔ N) : q x ∈ N := by
    obtain ⟨c, hcc, n, hnn, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, hqc c hcc, zero_add]
    exact N.sub_mem hnn (hpn n hnn)
  refine ⟨fun i => if i then p.comp e else q.comp e, ?_, ?_⟩
  · intro i L hl
    obtain ⟨hX, hC, hN, h0⟩ := hL L hl
    refine ⟨3, LinearMap.ext fun x => ?_⟩
    cases i
    · change q (e (L (q (e (L (q (e (L x)))))))) = 0
      exact hqc _ (hN _ (hqn _ (hX _ (hq _ (he _)))))
    · change p (e (L (p (e (L (p (e (L x)))))))) = 0
      rw [h0 _ ⟨hp _, hpn _ (hC _ (hp _))⟩, map_zero]
  · intro x
    simp [q]

end Interpolation

variable {V : Type*} [DecidableEq V] {H : V → Type*} [∀ v, AddCommGroup (H v)]
  [∀ v, Module ℂ (H v)] {T : Type*} [AddCommGroup T] [Module ℂ T] {Δ : Type*}
  {p : MultilinearMap ℂ H T} {P : (∀ v, H v) → Prop} {R : Δ → T →ₗ[ℂ] ℂ}
  {v : V} {K : Submodule ℂ (H v)} {par : Set (Submodule ℂ (H v))}

theorem localExpansion_of_crosses {B : Type*} (e : B → H v →ₗ[ℂ] H v)
    {X C N : B → Submodule ℂ (H v)}
    (h : ∀ b, Interpolation.Crosses (replacementPairs p P R v K par) (e b) (X b) (C b) (N b))
    (hsum : ∀ s : Finset (H v), (∀ x ∈ s, ∃ f, P f ∧ f v = x) →
      ∃ t : Finset B, ∀ x ∈ s, ∑ b ∈ t, e b x = x) :
    LocalExpansion p P R v K par := by
  classical
  choose u hu he using fun b => (h b).split
  refine localExpansion_of_criterion (fun j : B × Bool => u j.1 j.2)
    (fun j => hu j.1 j.2) ?_
  intro s hs
  obtain ⟨t, ht⟩ := hsum s hs
  refine ⟨t ×ˢ Finset.univ, fun x hx => ?_⟩
  rw [Finset.sum_product]
  simp only [he, ht x hx]

end Langlands.Stabilization.Ordinary.Spectral
