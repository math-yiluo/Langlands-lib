import Langlands.Stabilization.Global.LiftedAverage
import Langlands.Stabilization.Global.HeckeComparisonRows

/-! # Lifted traces through the ambient block and its elliptic descent -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Global
universe d a₁ b₁ c₁ y t z x

namespace LiftedTrace
variable {H H' : Type} [Group H] [Group H'] [TopologicalSpace H] [TopologicalSpace H']
  {M : HaarData H} {N : HaarData H'} {Q : Submodule ℂ (H → ℂ)} {V : Submodule ℂ (H' → ℂ)}
  (T : LiftedTrace.{y} M Q) (S : LiftedTrace.{z} N V) (r : S.extension)

/-- Corresponding tests and lifted actions, with two scalar normalizations. -/
def Pullback {X : Type x} (f : X → Q) (g : X → V) : Prop :=
  ∃ (σ : H ≃ₜ* H') (a c : ℂ), T.Transport S r σ a ∧
    ∀ i h, (f i).val h = c * (g i).val (σ h)

/-- Conjugate images in a common group detecting the central subgroup of `T`. -/
def Related : Prop :=
  ∃ (G : Type) (_g : Group G) (p : T.extension →* G) (q : S.extension →* G),
    p.ker = T.Z ∧ IsConj (p T.lift) (q r)

end LiftedTrace

namespace LocalFamily.Expansion
variable {A : LocalFamily.{d,a₁}} {P : Expansion.{d,a₁,b₁,c₁} A}
  {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H} {Q : Submodule ℂ (H → ℂ)}
  {S : Standards.{d,a₁,b₁,c₁,z,t} P} (D : S.Descent)

/-- A fixed placement and its other embeddings give conjugate Levi actions
on corresponding constant terms, allowing for scalar changes of lift. -/
def Standards.Descent.Conjugates (a : S.Std) (r : (S.block a).Lift) (e : D.Emb a r) : Prop :=
  ∀ k : D.Emb a r, let j : D.Occurrence := ⟨a,r,e⟩
    let i : D.Occurrence := ⟨a,r,k⟩
    (D.lift i).Pullback (D.lift j) (D.lift j).lift
      (fun X : A.Fam => D.descend i (X.val (S.coord a)))
      (fun X : A.Fam => D.descend j (X.val (S.coord a)))

/-- The supplementary character is transported to an ambient induced
block. The distinguished placement in its constant term detects the
identity class in the cover modulo the center. -/
def Rows.Placed (R : Rows.{d,a₁,z,b₁,c₁} P) (central : R.J → Prop)
    (T : LiftedTrace.{y} M Q) (f : A.Fam → Q) : Prop :=
  ∃ (B : Standards.{d,a₁,b₁,c₁,z,t} P) (D : B.Descent) (h : D.Leading),
    (⟨R,central⟩ : Marked P) = ⟨D.rows h, fun j => D.trivial (D.orbit j)⟩ ∧
    ∃ (a : B.Std) (r : (B.block a).Lift) (e : D.Emb a r),
      let s := (B.block a).pick r.val
      T.Pullback (B.block a).total s f (fun X => X.val (B.coord a)) ∧
      T.Related (B.block a).total s ∧
      (D.trivial (D.orbit ⟨a,r,e⟩) → s = 1) ∧ D.Conjugates a r e

end LocalFamily.Expansion

/-- A noncentral supplementary character is proportional to an individual
nontrivial occurrence in the local comparison. -/
def LiftedDescentStatement : Prop :=
  LiftedAverageStatement.{0,z,y,z,t} → LiftedAverageStatement.{0,z,z,z,t} →
  TraceClassIdealStatement.{y,y} → TraceClassIdealStatement.{z,z} →
  OperatorTraceLinearityStatement.{y} → OperatorTraceLinearityStatement.{z} →
  OperatorTraceCyclicityStatement.{z,y} → OperatorTraceCyclicityStatement.{z,z} →
  ∀ {A : LocalFamily.{d,a₁}} {P : LocalFamily.Expansion.{d,a₁,b₁,c₁} A}
    (R : LocalFamily.Expansion.Rows.{d,a₁,z,b₁,c₁} P) (central : R.J → Prop)
    {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H} {Q : Submodule ℂ (H → ℂ)}
    (T : LiftedTrace.{y} M Q) (f : A.Fam → Q),
    R.Placed.{d,a₁,b₁,c₁,y,t,z} central T f → T.lift ∉ T.Z →
    ∃ j : R.J, ¬central j ∧ ∃ c : ℂ, ∀ X, T.value (f X) = c * R.trace j X

end Langlands.Stabilization.Global
