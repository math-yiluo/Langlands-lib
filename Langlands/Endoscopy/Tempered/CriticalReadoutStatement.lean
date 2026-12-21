import Langlands.Endoscopy.Tempered.CriticalSumStatement
import Langlands.Stabilization.StandardModel.CriticalComponents

/-! # Standard components on the common pure tests -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Simultaneous MokComponents Generic
open Langlands.Stabilization.StandardModel Langlands.Stabilization.Coefficient
open ParameterImage

universe j x c g v f h s a w y k r d b e u t U V

namespace WeakGlobalization.Signs
variable {ι : Type j} [Fintype ι] {B : Signs ι} (A : B.Presentation.{j,x}) (cse : Regime)
    {N : Lifts.{x,c} (X A cse)} {F : Type f}
    (D : Family.{x,c,g,v,f,h,s,a,w,y,k,r,d,b,e} N F)

/-- The two global product formulas on a single section of the raw signs.
The component group is identified with that of the standard parameter.
The test map has no component argument. -/
structure StandardProducts (C : ComponentTerms.{u,t}) where
  W : Type U
  [groupW : Group W]
  L : MatrixLGroup W
  T : Type V
  [groupT : Group T]
  ψ : ParameterImage L T
  det : Determinants B ψ
  ρ : B.raw →+ Additive ψ.Components
  reads : ReadsDeterminants det ρ
  comp : ψ.Components ≃* C.S
  lift : X A cse → B.raw
  section_eq : ∀ i, A.project (lift i) = i.val
  test : D.Test → C.H
  products : D.PureTerms C (fun i => comp (ρ (lift i)).toMul) test

attribute [instance] StandardProducts.groupW StandardProducts.groupT

/-- In the regular case the summation set is the geometric elliptic set,
with the specified rotation torus in the centralizer. -/
def ArthurProducts (C : ComponentTerms.{u,t}) : Prop :=
  ∃ P : StandardProducts.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,U,V} A cse D C,
    cse = .regular → ∃ J : Barred P.ψ.centralizer (fixedG P.L.untwisted),
      Finite P.ψ.scalars ∧ Nonempty (Rotations P.det) ∧
      ∀ s, P.comp s ∈ C.ell ↔ s ∈ P.ψ.ellipticSet J

/-- Read the determinant of the very same lift through the unitary labels. -/
def MokProducts {κ : Type} (odd : κ → Bool) (C : ComponentTerms.{u,t})
    (loc : Components odd ≃* C.S) (tag : κ → ι) : Prop :=
  ∃ P : StandardProducts.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,U,V} A cse D C,
    ReadsLabels P.ρ odd tag (loc.trans P.comp.symm)

end WeakGlobalization.Signs

/-- Descent for all raw representatives, with the two simultaneous product
formulas evaluated at one and the same test. -/
def CriticalReadoutStatement : Prop :=
  CriticalComponentsStatement.{U,V,j} → ComponentSignsStatement.{U,V,j} →
  TorusEllipticStatement.{j} →
  ∀ {ι : Type j} [Fintype ι] {B : Signs ι} (A : B.Presentation.{j,x}) (cse : Regime)
    {N : Lifts.{x,c} (Signs.X A cse)} {F : Type f}
    (D : Family.{x,c,g,v,f,h,s,a,w,y,k,r,d,b,e} N F) (C : ComponentTerms.{u,t}),
    (∀ P : Signs.StandardProducts.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,U,V} A cse D C,
      ∀ l : Signs.X A cse → B.raw, (∀ i, A.project (l i) = i.val) →
        D.PureTerms C (fun i => P.comp (P.ρ (l i)).toMul) P.test) ∧
    (Signs.ArthurProducts.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,U,V} A cse D C →
      Signs.ArthurTerms A cse D C) ∧
    ∀ {κ : Type} (odd : κ → Bool) (loc : Components odd ≃* C.S) (tag : κ → ι),
      B.MokLabels odd tag →
      Signs.MokProducts.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,U,V} A cse D odd C loc tag →
        Signs.MokTerms A cse D odd C loc tag

end Langlands.Endoscopy.Tempered
