import Langlands.Endoscopy.Tempered.CriticalReadoutStatement
import Langlands.Stabilization.StandardModel.ComponentForms

/-! # Components and tests of a realized critical family -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Simultaneous MokComponents Generic
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open Coefficient StandardModel.ParameterImage Langlands.Stabilization.Global Global.HeckeData
open Langlands.Global

universe j x c g v f h s a w y k r d b e U V

/-- The regular sum sees the geometric elliptic set. The other two sums
retain all components, including in the singleton case. -/
def ComponentTerms.criticalSet (C : ComponentTerms.{0,0}) : Regime → Finset C.S
  | .regular => C.ell
  | .symplecticDouble => Finset.univ
  | .orthogonalTriple => Finset.univ

/-- Determine the component bijection before choosing global forms.
Apply it to any realization of the two products, retaining its exact test. -/
def CriticalFormsStatement : Prop :=
  CriticalComponentsStatement.{U,V,j} → ComponentSignsStatement.{U,V,j} →
  TorusEllipticStatement.{j} → MokSignsStatement.{j,j} →
  ∀ {I : Type j} [Fintype I] {B : Signs I} (A : B.Presentation.{j,x}) (cse : Regime)
    {N : Lifts.{x,c} (Signs.X A cse)} {E : Type f}
    (D : Family.{x,c,g,v,f,h,s,a,w,y,k,r,d,b,e} N E), D.Inputs →
  ∀ {W : Type U} [Group W] {L : MatrixLGroup W} {P : Type V} [Group P]
    (ψ : ParameterImage L P) (det : Determinants B ψ),
    ∃ (ρ : B.raw →+ Additive ψ.Components) (α : A.S ≃ ψ.Components),
      ReadsDeterminants det ρ ∧ (∀ t, α (A.project t) = (ρ t).toMul) ∧
      (∀ {κ : Type} (odd : κ → Bool) (tag : κ → I), B.MokLabels odd tag →
        ∃ loc, ReadsLabels ρ odd tag loc) ∧
    ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{U,V,0})
      {F : Type} [Field F] [NumberField F]
      {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
      {H : HeckeData F G} {σ : Symmetries F G} {p : FinitePlace F}
      (X : ComponentForms ψ H σ p), X.Identities hs ha →
      let C := X.terms hs ha
      ∀ test : D.Test → C.H, D.PureTerms C (fun i => α i.val) test →
        (ψ.Generic → C.Generic) ∧
        (∀ {κ : Type} (odd : κ → Bool) (tag : κ → I) (loc : Components odd ≃* ψ.Components),
          ReadsLabels ρ odd tag loc →
            Signs.MokProducts.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,0,0,U,V} A cse D odd C loc tag) ∧
        ((cse = .regular → Finite ψ.scalars ∧ Nonempty (Rotations det)) →
          Signs.ArthurProducts.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,0,0,U,V} A cse D C ∧
          ∃ Z : C.Localization (C.criticalSet cse) D.comparison,
            (∀ i, (Z.comp i).val = α i.val) ∧ ∀ z, Z.test z = test z)

end Langlands.Endoscopy.Tempered
