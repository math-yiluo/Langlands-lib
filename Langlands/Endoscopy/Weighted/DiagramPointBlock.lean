import Langlands.Endoscopy.Weighted.OrthogonalTorusBlock
import Langlands.Endoscopy.Weighted.DiagramChamberDirection

/-! # Orthogonal point blocks for the two adjoint tori of the diagram -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard DiagramRootSymmetry Principal WeylCup
open scoped Classical

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G} [Fintype D.I]
  {Λ Γ : Type} [Group Λ] [Group Γ] {a : DiagramRootSymmetry C Λ} {h : Λ} {i : a.Pos}
  (w : a.AdjacentChamber h i) (hb : T.θ.indexEquiv '' D.simple = D.simple)
  {K : Type} [Field K] {M N : Type*} [CommGroup M] [CommGroup N] {Z : TorusComplex Λ M N}

namespace DiagramAmbient

/-- Restrict a character permutation preserving the restriction map.
This allows either direction of pullback for the twist. -/
def onHighest (C : DiagramAmbient P H G) (r : Roots C) (τ : Equiv.Perm D.I)
    (hτ : ∀ j, diagramRestriction C (τ j) = diagramRestriction C j) : Equiv.Perm (C.highestLifts r) :=
  τ.subtypeEquiv fun j => by
    obtain ⟨k,hk⟩ := C.highest_nonempty r
    change j ∈ C.highestLifts r ↔ τ j ∈ C.highestLifts r
    rw [C.highest_fibre hk,mem_fibre,mem_fibre,hτ]

omit [Fintype D.I] in
theorem twist_restrict (C : DiagramAmbient P H G) (τ : Equiv.Perm D.I)
    (hτ : τ = T.θ.indexEquiv ∨ τ = T.θ.indexEquiv.symm) (j : D.I) :
    diagramRestriction C (τ j) = diagramRestriction C j := by
  have h (k) : diagramRestriction C (T.θ.indexEquiv k) = diagramRestriction C k :=
    C.restrict_iterate k 1
  rcases hτ with rfl|rfl
  · exact h j
  · simpa only [Equiv.apply_symm_apply] using (h (T.θ.indexEquiv.symm j)).symm

end DiagramAmbient

namespace WeylCup.AbsoluteTorus

variable {δ : Λ →* MulAut Kˣ} {r : a.orientation.signs.Coordinates δ Z}
  {J : Type*} [Group J] [MulDistribMulAction Λ J] {n m : Λ → J} {j : M →* J}
  {L : SignedAction Γ a.orientation.signs} {g : J} {v : N} {A₀ B₀ : a.Pos → Kˣ}
  {x : L.Words r j n m g v A₀ B₀} {I I' : Type} [Fintype I] [Fintype I']
  (s : x.Sections I I') (hs : ∀ u, δ h u = u)

section Geometric
variable (U : AbsoluteTorus D.datum Z Kˣ)
  (hτ : ∀ j, diagramRestriction C (U.τ j) = diagramRestriction C j)
  (ha : U.Acts h (C.wallReflection hb i.val).val.weightEquiv (C.wallReflection hb i.val).val.coweightEquiv)

/-- Geometric block on the absolute highest roots, for a based twist. -/
def geometricBlock : ReflectionBlock Z h (C.highestLifts i.val → Kˣ) := by
  let e := w.highest_sections hb Kˣ (k := fun j : C.highestLifts i.val => j.val)
    Subtype.val_injective (fun j => j.property)
  exact U.block (fun _ hj _ hk => C.highest_orthogonal hb hj hk) ha (C.wall_weight hb i.val)
    (fun _ hj => C.wall_coroot hb hj) (C.onHighest i.val U.τ hτ) (fun _ => rfl)
    e.choose e.choose_spec.choose_spec.1

theorem geometric_diagonal (hd : ∀ t, ∃ b, r.coroot i t = U.eval (C.corootNorm i.val) b) :
    (geometricBlock w hb U hτ ha).Diagonal r i := by
  intro t
  obtain ⟨b,he⟩ := hd t
  refine ⟨fun _ => b,rfl,?_⟩
  change U.coroots (C.highestLifts i.val) (fun _ => b) = _
  rw [constant,← (C.highest_norms hb i.val).2,he]

def geometricPoint (hd : ∀ t, ∃ b, r.coroot i t = U.eval (C.corootNorm i.val) b)
    (hp : (geometricBlock w hb U hτ ha).WordParameter j v
      ((s.words w).first h) (g * (s.words w).second h * (h • g)⁻¹)) :
    SignedAction.Words.PointBlock (s.words w) h i (C.highestLifts i.val) :=
  s.point w hs _ (geometric_diagonal w hb U hτ ha hd) hp

end Geometric

section Dual
variable (U : AbsoluteTorus D.datum.flip Z Kˣ)
  (hτ : ∀ j, diagramRestriction C (U.τ j) = diagramRestriction C j)
  (ha : U.Acts h (C.wallReflection hb i.val).val.coweightEquiv (C.wallReflection hb i.val).val.weightEquiv)

/-- Dual block on the corresponding absolute coroots, for a based twist. -/
def dualBlock : ReflectionBlock Z h (C.highestLifts i.val → Kˣ) := by
  let e := w.highest_sections hb Kˣ (k := fun j : C.highestLifts i.val => j.val)
    Subtype.val_injective (fun j => j.property)
  exact U.block (fun _ hj _ hk hn => C.highest_orthogonal hb hk hj hn.symm) ha (C.wall_coweight hb i.val)
    (fun _ hj => C.wall_root hb hj) (C.onHighest i.val U.τ hτ) (fun _ => rfl)
    e.choose_spec.choose e.choose_spec.choose_spec.2

theorem dual_diagonal (hd : ∀ t, ∃ b, r.coroot i t = U.eval (C.rootNorm i.val) b) :
    (dualBlock w hb U hτ ha).Diagonal r i := by
  intro t
  obtain ⟨b,he⟩ := hd t
  refine ⟨fun _ => b,rfl,?_⟩
  change U.coroots (C.highestLifts i.val) (fun _ => b) = _
  rw [constant]
  exact (congrArg (fun y => U.eval y b) (C.highest_norms hb i.val).1.symm).trans he.symm

def dualPoint (hd : ∀ t, ∃ b, r.coroot i t = U.eval (C.rootNorm i.val) b)
    (hp : (dualBlock w hb U hτ ha).WordParameter j v
      ((s.words w).first h) (g * (s.words w).second h * (h • g)⁻¹)) :
    SignedAction.Words.PointBlock (s.words w) h i (C.highestLifts i.val) :=
  s.point w hs _ (dual_diagonal w hb U hτ ha hd) hp

end Dual
end WeylCup.AbsoluteTorus
end Langlands.Endoscopy.Weighted
