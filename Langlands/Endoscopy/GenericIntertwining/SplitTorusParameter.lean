import Langlands.Endoscopy.GenericIntertwining.PadicClassical
import Langlands.LocalFactor.CommonClosureRankOneEpsilon

/-! # The p-adic parameter on the root lines of a split minimal Levi -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureWeilDeligne
open ClassicalTits LiftScalar ClassicalWeight Aubert.General
open scoped Classical

universe u v l g d

namespace SplitTorus

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {k : Kind} {n : ℕ} {L : Levi k n} {K : Type l} [Field K] [Algebra E.field K]
  {G : Type g} [Group G] [TopologicalSpace G] {U : Frame k n K G} {D : Parabolic G}

/-- Recover coordinates by evaluation on the standard cocharacters. -/
def coordinates (β : Weight n) : Lattice n := fun i => β (axis i)

/-- Continuity of evaluation in the local topology used for reciprocity. -/
def ContinuousEval (h : U.Realizes L D E.field) : Prop :=
  letI := (fieldData F E).topology
  ∀ y : L.splitCenter, Continuous (Frame.eval h y)

/-- The Weil character obtained by restricting the inducing character
along a cocharacter and pulling back through reciprocity. -/
def pullback (e : ReciprocityFamily F) (h : U.Realizes L D E.field) (hc : ContinuousEval h)
    (χ : D.M →ₜ* ℂˣ) (y : L.splitCenter) : weilSubgroup F E →ₜ* ℂˣ := by
  letI := (fieldData F E).topology
  exact weilCharacter F e E (χ.comp ⟨Frame.eval h y, hc y⟩)

end SplitTorus

open SplitTorus

/-- For a full split central lattice, realize the parameter by character
lines on the absolute coroots and identify the split central action. -/
def SplitTorusParameterStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (e : ReciprocityFamily F)
    (E : Extension F) (ψ : AdditiveCharacter F E)
    (w : weilSubgroup F E), reciprocityUnits F e E w = -1 →
  ∀ {k : Kind} {n : ℕ} (L M N : Levi k n) (full : ∀ α : Lattice n, α ∈ L.splitCenter)
    (a b : Signed n) (P : Path (Weight n)) (x : L.splitCenter) (c : Weight n → L.splitCenter),
    ClassicalWeight.Realizes L M N a b P x c →
  ∀ {K : Type l} [Field K] [Algebra E.field K] {G : Type g} [Group G] [TopologicalSpace G]
    {U : Frame k n K G} {D : Parabolic G} (h : U.Realizes L D E.field)
    (hc : ContinuousEval h) (χ : D.M →ₜ* ℂˣ),
    ∃ J : PadicClassical.Parameter.{u,v} ψ w L P,
      J.splitting = .split ∧
      (∀ β, J.pair β = characterPair F E (pullback e h hc χ ⟨coordinates β, full _⟩)) ∧
      (∀ y : L.splitCenter, (J.torus y.val).toMul = χ (Frame.eval h y (-1))) ∧
      ∀ {V : Type d} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ D.M V),
        (∀ m v, π m v = (χ m : ℂ) • v) →
        ∀ y : L.splitCenter, ∀ v : V, π (Frame.eval h y (-1)) v = ((J.torus y.val).toMul : ℂ) • v

end Langlands.Endoscopy.GenericIntertwining
