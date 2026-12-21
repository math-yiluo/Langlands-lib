import Langlands.Endoscopy.Tempered.ProjectedSourceStatement
import Langlands.Endoscopy.Tempered.LeviOrbitCountStatement
import Langlands.Endoscopy.Tempered.FiniteCoverProof
import Langlands.Endoscopy.Tempered.FiniteInsideProof

/-! # Selection of paired operators from finite local data -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Induction ConnectedLevi LeviSections MeasureTheory TablePlace

universe u v w i g r o a j l t k b y

namespace FiniteLocal

/-- Identify both the action and its paired map, allowing the conjugate action. -/
def PairedEquiv {H : Type g} [Group H] [TopologicalSpace H] (c : H ≃ₜ* H)
    {V : Type y} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V)
    (B : ρ.IntertwiningMap ρ) {W : Type b} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ H W) (T : σ.IntertwiningMap σ) : Prop :=
  (∃ e : ρ.Equiv σ, e.toLinearEquiv.conj B.toLinearMap = T.toLinearMap) ∨
    ∃ e : ρ.Equiv (σ.comp c.toMonoidHom), e.toLinearEquiv.conj B.toLinearMap = T.toLinearMap

/-- In the covering case select the fixed classes by connected Levi orbits.
In the contained case select the residual occurrences bijectively. -/
def Selection (P : TablePlace.{u,v,w,i,g,r,o,a})
    {Z : Type k} {W : Z → Type b} [∀ d, AddCommGroup (W d)] [∀ d, Module ℂ (W d)]
    (Y : ∀ d, Representation ℂ P.H (W d)) (T : ∀ d, (Y d).IntertwiningMap (Y d)) : Prop :=
  (∃ (C : Cover.{u,v,w,i,g,r,o,a,j,l,t} P) (S : C.E.Series)
      (pick : FixedClass C.E.C C.E.W → Z),
    (∀ d, PairedEquiv P.c (C.E.Y d.val)
      (paired (model P) (identity P) (C.T d.val) (C.E.pairing S d)) (Y (pick d)) (T (pick d))) ∧
    (let _ : MeasurableSpace C.E.L.toSubgroup := borel _
     ∃ ν : Measure C.E.L.toSubgroup, ν.IsHaarMeasure ∧ ∀ z : Z, ∃ d : C.E.J,
       OrbitFibre C.E.L.toSubgroup ν P.inducingAt C.E.C S.label
         {d' | (C.E.tag d').map pick = some z} d P.sourceIndex)) ∨
  (∃ (I : Inside.{u,v,w,i,g,r,o,a,l,t} P) (pick : P.residualOcc ≃ Z),
    ∀ b, PairedEquiv P.c (P.piece b) (I.connectedOperator b) (Y (pick b)) (T (pick b)))

end FiniteLocal

/-- Recover the selection on the trace resolution, including the count
and cancellation against the ambient index. -/
def FiniteSelectionStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) [NonarchimedeanGroup P.H] [LocallyCompactSpace P.H],
    (∀ K : OpenSubgroup (P.R.linear.Levi P.p), ∃ L : OpenSubgroup (P.R.linear.Levi P.p),
      IsCompact (L : Set (P.R.linear.Levi P.p)) ∧ L ≤ K) →
    ∀ {Z : Type k} {W : Z → Type b} [∀ d, AddCommGroup (W d)] [∀ d, Module ℂ (W d)]
      (Y : ∀ d, Representation ℂ P.H (W d)) (T : ∀ d, (Y d).IntertwiningMap (Y d)),
      FiniteLocal.Selection.{u,v,w,i,g,r,o,a,j,l,t,k,b} P Y T →
      P.sourceIndex ≠ 0 ∧ scale P.sourceIndex P.sourceIndex = 1 ∧
      P.SourceSelection.{u,v,w,i,g,r,o,a,j,max g r,0,l,t,k,b} Y T P.sourceIndex

end Langlands.Endoscopy.Tempered
