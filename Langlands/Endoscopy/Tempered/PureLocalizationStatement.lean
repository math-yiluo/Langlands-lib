import Langlands.Endoscopy.Tempered.ComponentLocalization
import Langlands.Endoscopy.Tempered.SimultaneousTestsStatement
import Langlands.Endoscopy.Tempered.WeakComponents

/-! # Pure products and localization of the global terms -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Simultaneous WeakGlobalization

universe x c g v f h s a w y k r d b e j u t

/-- Factorizations of the two global terms separately on a pure test. A presentation
with the given source may be chosen for each component. The global test is common. -/
def Simultaneous.Family.PureTerms {X : Type x} {N : Lifts.{x,c} X} {F : Type f}
    (D : Family.{x,c,g,v,f,h,s,a,w,y,k,r,d,b,e} N F) (C : ComponentTerms.{u,t})
    (index : X → C.S) (test : D.Test → C.H) : Prop :=
  ∀ z : D.Test, ∀ i, ∃ z' : D.Test, z.src = z'.src ∧
    C.op (index i) (test z) = (D.distinguished.pair i).op z'.src.f *
      (∏ v, ((D.aux v).pair i).op (z'.src.p v)) * D.atInfinity i z'.src.t *
      ∏ v ∈ z'.extra, ((D.away v).pair i).op (z'.src.away v) ∧
    C.endo (index i) (test z) = (D.distinguished.pair i).stable (z'.tgt i).g *
      (∏ v, ((D.aux v).pair i).stable ((z'.tgt i).q v)) *
      (∏ v, ((D.arch v).pair i).stable ((z'.tgt i).h v)) *
      ∏ v ∈ z'.extra, ((D.away v).pair i).stable ((z'.tgt i).away v)

/-- Identify all simultaneous tests with the corresponding component terms,
keeping the specified component map and pure test map. -/
def PureLocalizationStatement : Prop :=
  ∀ {ι : Type j} [Fintype ι] {B : Signs ι} (A : B.Presentation.{j,x}) (cse : Regime)
    {N : Lifts.{x,c} (Signs.X A cse)} {F : Type f}
    (D : Family.{x,c,g,v,f,h,s,a,w,y,k,r,d,b,e} N F), D.Inputs →
  ∀ (C : ComponentTerms.{u,t}) (T : Finset C.S) (α : A.S ≃ C.S),
    (∀ p, Signs.InSum A cse p ↔ α p ∈ T) →
    ∀ test : D.Test → C.H, D.PureTerms C (fun i => α i.val) test →
    ∃ L : C.Localization T D.comparison,
      (∀ i, (L.comp i).val = α i.val) ∧ ∀ z, L.test z = test z

end Langlands.Endoscopy.Tempered
