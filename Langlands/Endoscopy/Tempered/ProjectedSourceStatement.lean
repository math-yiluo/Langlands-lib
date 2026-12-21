import Langlands.Endoscopy.Tempered.GlobalizedWeakStatement
import Langlands.Endoscopy.Tempered.SelectedTraceStatement

/-! # Paired operators on selected outer orbits -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Simultaneous HarmonicAnalysis MeasureTheory

universe u v w i g r o a j y t l q k b x c G V f h

namespace TablePlace

/-- Group blocks by representation and paired map, allowing the conjugate action.
Counts include all occurrences of each block. -/
def OrbitSelection {H : Type g} [Group H] [TopologicalSpace H] (c : H ≃ₜ* H)
    {I : Type j} [Fintype I] {A : I → Type y} [∀ i, AddCommGroup (A i)] [∀ i, Module ℂ (A i)]
    (R : ∀ i, Representation ℂ H (A i)) (B : ∀ i, (R i).IntertwiningMap (R i)) (m : I → ℕ)
    {Z : Type k} {W : Z → Type b} [∀ d, AddCommGroup (W d)] [∀ d, Module ℂ (W d)]
    (Y : ∀ d, Representation ℂ H (W d)) (T : ∀ d, (Y d).IntertwiningMap (Y d)) (n : ℕ) : Prop :=
  ∃ pick : I → Z,
    (∀ i, (∃ e : (R i).Equiv (Y (pick i)),
      e.toLinearEquiv.conj (B i).toLinearMap = (T (pick i)).toLinearMap) ∨
     (∃ e : (R i).Equiv ((Y (pick i)).comp c.toMonoidHom),
      e.toLinearEquiv.conj (B i).toLinearMap = (T (pick i)).toLinearMap)) ∧
    ∀ d, (∑ i, if pick i = d then m i else 0) = n

/-- Data on either parabolic geometry. In the two-coset case each residual
occurrence accounts for both cosets before division by the ambient index. -/
def SourceSelection (P : TablePlace.{u,v,w,i,g,r,o,a})
    {Z : Type k} {W : Z → Type b} [∀ d, AddCommGroup (W d)] [∀ d, Module ℂ (W d)]
    (Y : ∀ d, Representation ℂ P.H (W d)) (T : ∀ d, (Y d).IntertwiningMap (Y d)) (n : ℕ) : Prop :=
  (∃ D : P.Detection.{u,v,w,i,g,r,o,a,j,y,t,l,q}, OrbitSelection P.c D.Y D.T D.S.count Y T n) ∨
  (∃ D : P.TwoCoset.{u,v,w,i,g,r,o,a,l,q},
    OrbitSelection P.c P.piece D.T (fun _ => P.sourceIndex) Y T n)

end TablePlace
open TablePlace

/-- Evaluate the localized source on the selected family, with the common count
per orbit and the ambient index kept separate. -/
def ProjectedSourceStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure],
    Function.Involutive P.c →
    ∀ {Z : Type k} [Fintype Z] {W : Z → Type b} [∀ d, AddCommGroup (W d)] [∀ d, Module ℂ (W d)]
      (Y : ∀ d, Representation ℂ P.H (W d)) (hY : ∀ d, IsAdmissible (Y d))
      (T : ∀ d, (Y d).IntertwiningMap (Y d)) (n : ℕ), n ≠ 0 →
      P.SourceSelection.{u,v,w,i,g,r,o,a,j,y,t,l,q,k,b} Y T n →
      let op := operatorSum P.haar Y hY T
      let α := scale P.sourceIndex n
      P.LocalDetection.{u,v,w,i,g,r,o,a,j,y,t,l,q} ∧ α ≠ 0 ∧
      (∀ s, P.R.value P.p P.z (P.extend (outerAverage P.c s)) = α * op (outerAverage P.c s)) ∧
      ∀ {X : Type x} {N : Lifts.{x,c} X} {F : Type f} (D : Place.{x,c,G,V,f,h} N F)
        (d : X) (φ : SchwartzBruhat P.H → F), P.SourceAt D d φ →
        ∀ s, (D.pair d).op (φ s) = α * op (outerAverage P.c s)

end Langlands.Endoscopy.Tempered
