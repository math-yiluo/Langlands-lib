import Langlands.Endoscopy.CoTempered.InitialBranch

/-! # Restricting the induction at exponent zero to a degree bound -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR Packet Finsupp Multiset
open scoped Classical

universe a w t v k i g r o h j p

namespace InitialCut

/-- Induction on all classes, together with the families on which it will be
used and the change of degree there. -/
structure Data (U : Type a) where
  A : Module.End ℕ (U →₀ ℕ)
  eligible : U → Prop
  degree : U → ℕ
  cap : ℕ
  step : ℕ
  raises : ∀ x y, eligible x → A (single x 1) y ≠ 0 →
    eligible y ∧ degree y = degree x + step

variable {U : Type a}

/-- Keep a whole column exactly when the next degree fits on the selected families. -/
def retained (D : Data U) : Module.End ℕ (U →₀ ℕ) :=
  linearCombination ℕ fun x => if D.eligible x ∧ D.degree x + D.step ≤ D.cap then
    D.A (single x 1) else 0

/-- Powers on inputs whose final degree fits, and compatibility with an
involution or permutation preserving degree and the selected families. -/
structure Laws (D : Data U) : Prop where
  power : ∀ k x, D.eligible x → D.degree x + k * D.step ≤ D.cap →
    (retained D ^ k) (single x 1) = (D.A ^ k) (single x 1)
  commute : ∀ a : Equiv.Perm U, (∀ x, D.eligible (a x) ↔ D.eligible x) →
    (∀ x, D.degree (a x) = D.degree x) → AubertDerivative a D.A D.A →
    AubertDerivative a (retained D) (retained D)

/-- Comparisons on one eligible family. Only the branching and multiplicity
bounds for inductions landing within the table are needed. -/
structure Full {W : Type w} [DecidableEq W] (X : JacquetSpectrum.{w,v,a} W)
    (b : W) (D : Data X.U) : Prop where
  eligible : ∀ t, D.eligible (X.code t)
  bound : ∀ t, D.degree (X.code t) ≤ D.cap
  rule : UnitaryDerivative (X.jac b 1) D.A 2
  restrict : ∀ t, D.degree (X.code t) + D.step ≤ D.cap →
    PairRestriction X.system X.code t D.A (replicate 2 (b,1))
  simple : ∀ t, D.degree (X.code t) + D.step ≤ D.cap → ∀ u, D.A (single (X.code t) 1) u ≤ 1
  reduced : ∀ t, ¬replicate 2 (b,1) ≤ X.param t → X.jac b 1 (single (X.code t) 1) = 0
  remove : ∀ t, replicate 2 (b,1) ≤ X.param t → ∃ s,
    single (X.code t) 1 ≤ D.A (single (X.code s) 1) ∧
    single (X.code s) 1 ≤ X.jac b 1 (single (X.code t) 1)

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {W : Type w} [DecidableEq W]

/-- The given occurrence as a point of its own family. -/
def point (T : JacquetTable B W) (σ : TableOcc B) : (T.familySpectrum σ).Rep :=
  ⟨σ,by
    have refl (G : Index (Quadratic V)) : G.SameFamily G := by
      cases G <;> simp [Index.SameFamily]
    exact ⟨refl _,rfl⟩⟩

/-- Full induction data along a line, including the new-pair packet only at
eligible discrete inputs with an in-range target. -/
structure Line (T : JacquetTable B W) (b : W) (D : Data (TableIrr B)) : Prop where
  present : ∀ x : TableOcc B, (b,1) ∈ x.param T.L → D.eligible x.code
  family : ∀ x : TableOcc B, D.eligible x.code → Full (T.familySpectrum x) b D
  packet : ∀ x : TableOcc B, InitialDiscrete T.system x → (∀ d, (b,d) ∉ x.param T.L) →
    D.eligible x.code → D.degree x.code + D.step ≤ D.cap →
    Nonempty (InitialPairPacket.{w,max t o,max (g+1) (r+1) v,h,j,p}
      (T.familySpectrum x).system (T.familySpectrum x).code b D.A (point T x))

end InitialCut

open InitialCut

/-- Pass from the full operators to the bounded unitary and line comparisons
used by the initial branch, preserving powers in range and Aubert commutation. -/
def InitialCutStatement : Prop :=
  (∀ {U : Type a} (D : Data U), Laws D) ∧
  (∀ {W : Type w} [DecidableEq W] (X : JacquetSpectrum.{w,v,a} W) (b : W) (D : Data X.U),
    Full X b D → ∃ Y : InitialBounded.Unitary X b (retained D), Y.A = D.A) ∧
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {W : Type w} [DecidableEq W]
    (T : JacquetTable B W) (D : W → Data (TableIrr B)) (b : W),
    Line.{w,t,v,k,i,g,r,o,h,j,p} T b (D b) →
    InitialBranch.Line.{g,r,i,o,w,t,v,k,h,j,p} T (fun c => retained (D c)) b

end Langlands.Endoscopy.CoTempered
