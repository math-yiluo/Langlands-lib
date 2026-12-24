import Langlands.Stabilization.Geometric.HeightDomainProducts

/-! # Local support bounds for products on the Levi height domain -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.TraceFormula.Ordinary
open scoped Classical CategoryTheory.MonObj

universe u t

namespace Langlands.Stabilization.Geometric

open GeometricTests
attribute [local instance] Component.pointTopology partTopology domainTopology

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {m : GlobalLeviEmbedding M G} {v : V}
    {H : V → Type t} [∀ w, AddCommGroup (H w)] [∀ w, Module ℂ (H w)]

/-- Pull a local representative back to the central height domain by evaluation
at a single place, keeping the local component of the point. -/
def pullFactor (W : GlobalCentralTorus M) (w : V)
    (r : H w →ₗ[ℂ] ((M.localGroup w.val).toMultipleGroup.points → ℂ)) :
    H w →ₗ[ℂ] (W.Domain V → ℂ) :=
  LinearMap.pi fun x => (LinearMap.proj ⟨x.1 w, x.2.val w⟩).comp r

/-- Restriction of a local representative to a component coming from `i`. -/
def componentFactor (M : GlobalKGroup F) (i : M.Index) (w : V)
    (r : H w →ₗ[ℂ] ((M.localGroup w.val).toMultipleGroup.points → ℂ)) :
    H w →ₗ[ℂ] (M.factorPoints i w.val → ℂ) :=
  LinearMap.pi fun x => (LinearMap.proj ⟨(M.localization w.val).index i, x⟩).comp r

/-- The distinguished place has full relative rank on each component.
Only there do we use the two p-adic height bounds in place of compact
support modulo the centre. -/
structure LeviProductBounds (m : GlobalLeviEmbedding M G) (W : GlobalCentralTorus M)
    (v : V) (r : ∀ w : V, H w →ₗ[ℂ] ((M.localGroup w.val).toMultipleGroup.points → ℂ)) : Prop where
  place : ∀ i, v ∈ M.splittingCoordinates i (m.map i) V
  special : ∀ i f, M.SupportBoundsAt i (m.map i) v.val (W.factorImage i v.val)
    (componentFactor M i v (r v) f)
  other : ∀ i (w : V), w ≠ v → ∀ f, HasCompactSupportModulo (W.factorImage i w.val)
    (componentFactor M i w (r w) f)

namespace LeviProductBounds

variable {r : ∀ w : V, H w →ₗ[ℂ] ((M.localGroup w.val).toMultipleGroup.points → ℂ)}

private theorem zero_special (m : GlobalLeviEmbedding M G) (W : GlobalCentralTorus M)
    (i : M.Index) (x : Place F) (hx : x ∈ geometricPlaces V (m.map i)) :
    M.SupportBoundsAt i (m.map i) x (W.factorImage i x) 0 := by
  cases x with
  | inl a => simp at hx
  | inr a =>
    exact ⟨fun _ => ⟨∅, isCompact_empty, by simp⟩, ∅, isCompact_empty, by simp⟩

theorem supported (h : LeviProductBounds m W v r) (i : M.Index) (f : ∀ w, H w) :
    m.SupportedProducts V i W (fun x => ∏ w : V, componentFactor M i w (r w) (f w) (x w)) := by
  let L := fun w : V => componentFactor M i w (r w)
  let s := M.splittingCoordinates i (m.map i) V
  let E := fun w : s => if w.val = v then LinearMap.range (L w.val) else ⊥
  let B := fun w : V => if w = v then ⊥ else LinearMap.range (L w)
  refine ⟨E, B, ?_, ?_, ?_⟩
  · rintro ⟨w, hw⟩ g hg
    by_cases he : w = v
    · subst w
      rw [show E ⟨v, hw⟩ = LinearMap.range (L v) by simp [E]] at hg
      obtain ⟨a, rfl⟩ := hg
      exact h.special i a
    · rw [show E ⟨w, hw⟩ = ⊥ by simp [E, he], Submodule.mem_bot] at hg
      subst g
      exact zero_special m W i w.val (Finset.mem_filter.mp hw).2
  · intro w g hg
    by_cases he : w = v
    · rw [show B w = ⊥ by simp [B, he], Submodule.mem_bot] at hg
      subst g
      exact hasCompactSupportModulo_zero
    · rw [show B w = LinearMap.range (L w) by simp [B, he]] at hg
      obtain ⟨a, rfl⟩ := hg
      exact h.other i w he a
  · let a : E ⟨v, h.place i⟩ := ⟨L v (f v), by
      rw [show E ⟨v, h.place i⟩ = LinearMap.range (L v) by simp [E]]
      exact ⟨_, rfl⟩⟩
    let b : ∀ w, B w := fun w => if he : w = v then 0 else ⟨L w (f w), by
      rw [show B w = LinearMap.range (L w) by simp [B, he]]
      exact ⟨_, rfl⟩⟩
    apply Submodule.subset_span
    refine ⟨⟨v, h.place i⟩, a, b, ?_⟩
    funext x
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
    apply congrArg (fun z => L v (f v) (x v) * z)
    refine Finset.prod_congr ?_ ?_
    · ext w
      simp
    intro w hw
    have hw' : w ≠ v := by simpa using hw
    simp [b, hw', L]

/-- The single-place support condition for `HeightDomainProducts`. -/
theorem compactSupport (h : LeviProductBounds m W v r) (c : m.Center Z W) (f : ∀ w, H w) :
    CompactSupportMod W V (domainProduct (fun w => pullFactor W w (r w)) f) := by
  let g : M.Points V → ℂ := fun x => ∏ w : V, r w (f w) ⟨x.1 w, x.2 w⟩
  exact GlobalLeviEmbedding.compactSupportMod_of_supportedProducts V c (f := g)
    (fun i => h.supported i f)

end LeviProductBounds

end Langlands.Stabilization.Geometric
