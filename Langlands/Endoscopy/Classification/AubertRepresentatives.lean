import Langlands.Endoscopy.Classification.SwapPrincipal

/-! # Choice of rational representatives for principal matching -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory TraceFormula HarmonicAnalysis
universe m n u v w i g r o a
namespace PrincipalCuts
variable {A : LocalGroup.{m}} {B : LocalGroup.{n}} {θ : MulAut A.X}

/-- Neither list repeats a rational conjugacy class. -/
def Row.Separated (R : Row A B θ) : Prop :=
  (∀ (i j : R.source) (x : A.X), twistedConj θ.toMonoidHom x i.val.point = j.val.point → i = j) ∧
  (∀ (i j : R.target) (x : B.X), twistedConj (1 : MulAut B.X).toMonoidHom x i.val.point =
    j.val.point → i = j)

/-- A class can be represented by any of its points, simultaneously on both sides. -/
def Replete (rows : Set (Row A B θ)) : Prop :=
  ∀ R ∈ rows, R.Separated ∧ ∀ (g : R.source → A.X) (h : R.target → B.X),
    ∃ S ∈ rows, ∃ c : R.Change (θ := θ) (τ := θ)
      (ContinuousMulEquiv.refl _) (fun _ => rfl)
      (ContinuousMulEquiv.refl _) S,
      (∀ i, (c.src i).val.point = twistedConj θ.toMonoidHom (g i) i.val.point) ∧
      (∀ j, (c.tgt j).val.point = twistedConj (1 : MulAut B.X).toMonoidHom (h j) j.val.point)

/-- Closure under changes of rational representatives with the same normalized measures. -/
inductive RepresentativeClosure (rows : Set (Row A B θ)) : Row A B θ → Prop
  | base {R} (hr : R ∈ rows) : RepresentativeClosure rows R
  | change {R S : Row A B θ} (hr : RepresentativeClosure rows R) (hs : S.Separated)
      (c : R.Change (θ := θ) (τ := θ)
      (ContinuousMulEquiv.refl _) (fun _ => rfl) (ContinuousMulEquiv.refl _) S) :
      RepresentativeClosure rows S

/-- The equations obtained by allowing changes of representatives. -/
def saturation (rows : Set (Row A B θ)) : Set (Row A B θ) := {R | RepresentativeClosure rows R}

theorem matches_saturation (rows : Set (Row A B θ)) (f : SchwartzBruhat A.X)
    (t : SchwartzBruhat B.X) :
    (∀ R ∈ saturation rows, R.Matches f t) ↔ ∀ R ∈ rows, R.Matches f t := by
  refine ⟨fun h R hR => h R (RepresentativeClosure.base hR), ?_⟩
  intro h R hR
  change RepresentativeClosure rows R at hR
  induction hR with
  | base hr => exact h _ hr
  | change _ _ c ih => exact c.matches Measure.map_id Measure.map_id (fun _ => rfl) (fun _ => rfl) ih

end PrincipalCuts

namespace PacketTable.Transfers
open PrincipalCuts
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {rows : D.PrincipalRows x}

theorem PresentsRows.saturation (h : D.PresentsRows x rows) : D.PresentsRows x (saturation rows) :=
  fun f t => (h f t).trans (matches_saturation rows f _).symm

end PacketTable.Transfers
end Langlands.Endoscopy.Classification
