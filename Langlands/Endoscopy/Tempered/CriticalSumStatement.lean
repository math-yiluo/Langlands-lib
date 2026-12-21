import Langlands.Endoscopy.Tempered.ArthurSummedStatement
import Langlands.Endoscopy.Tempered.MokSummedStatement
import Langlands.Endoscopy.Tempered.PureLocalizationStatement
import Langlands.Endoscopy.Tempered.MokSignsStatement

/-! # The critical global identities on the simultaneous family -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Simultaneous MokComponents

universe j x c g v f h s a w y k r d b e u t u' t' m n l p i o z

namespace WeakGlobalization.Signs
variable {ι : Type j} [Fintype ι] {B : Signs ι} (A : B.Presentation.{j,x}) (cse : Regime)
    {N : Lifts.{x,c} (X A cse)} {F : Type f}
    (D : Family.{x,c,g,v,f,h,s,a,w,y,k,r,d,b,e} N F)

/-- Each raw representative of an index gives the component at which
both product formulas are evaluated on the common pure test. -/
def PureAt (C : ComponentTerms.{u,t}) (ρ : B.raw → C.S) : Prop :=
  ∃ (index : X A cse → C.S) (test : D.Test → C.H),
    (∀ i a, A.project a = i.val → index i = ρ a) ∧ D.PureTerms C index test

/-- The determinant quotient for Arthur, with the ellipticity criterion
on determinants required only in the regular case. -/
def ArthurTerms (C : ComponentTerms.{u,t}) : Prop :=
  ∃ ρ : B.raw →+ Additive C.S, Function.Surjective ρ ∧
    (∀ a, ρ a = 0 ↔ ∃ b : Bit, ∀ i, a.val i = b * B.z i) ∧
    (cse = .regular → ∀ a, (ρ a).toMul ∈ C.ell ↔ ∀ i, B.mult i = 2 → a.val i = 1) ∧
    PureAt A cse D C (fun a => (ρ a).toMul)

/-- The unitary global terms evaluated at the localized determinant classes. -/
def MokTerms {κ : Type} (odd : κ → Bool) (C : ComponentTerms.{u,t})
    (loc : Components odd ≃* C.S) (tag : κ → ι) : Prop :=
  B.MokLabels odd tag ∧ PureAt A cse D C (fun a => loc (QuotientGroup.mk' _ (mokSignsOf tag a)))

/-- The two elliptic cases, with the companion pair when there is just
one doubled constituent, and the exceptional comparison of Arthur. -/
def ArthurCase : Prop :=
  (cse = .regular ∧
    ((∃ P : ArthurSummed.EllipticPair.{u,t,m,n,l,p,i,o,z}, ArthurTerms A cse D P.C) ∨
     (∃ P : ArthurSummed.DoubledPair.{u,t,u',t',m,n,l,p,i,o,z}, ArthurTerms A cse D P.C))) ∨
  ((cse = .symplecticDouble ∨ cse = .orthogonalTriple) ∧
    ∃ P : ArthurSummed.ExceptionalPair.{u,t}, P.C.Generic ∧ ArthurTerms A cse D P.C)

/-- The labeling of the regular unitary cases includes exactly the
orthogonal double planes on the initial segment. -/
def MokRegular (q r : ℕ) (C : ComponentTerms.{u,t}) (loc : Case1 q r ≃* C.S) : Prop :=
  ∃ tag : Fin r → ι, MokTerms A cse D (odd1 q r) C loc tag ∧
    ∀ j, B.mult j = 2 ↔ ∃ k, tag k = j ∧ k.val < q

/-- The four branches of Mok's restricted comparison. -/
def MokCase : Prop :=
  (cse = .regular ∧
    ((∃ q r : ℕ, ∃ P : MokSummed.EllipticPair.{u,t,m,n,l,p,i,o,z} q r,
      MokRegular A cse D q r P.C P.loc) ∨
     (∃ P : MokSummed.DoubledPair.{u,t,m,n,l,p,i,o,z}, MokRegular A cse D 1 1 P.C P.loc))) ∨
  (cse = .symplecticDouble ∧ ∃ r : ℕ, 2 ≤ r ∧ ∃ P : MokSummed.ExceptionalPair.{u,t} (odd2 r),
    ∃ tag, MokTerms A cse D (odd2 r) P.C P.loc tag) ∨
  (cse = .orthogonalTriple ∧ ∃ r : ℕ, 1 ≤ r ∧ ∃ P : MokSummed.ExceptionalPair.{u,t} (odd3 r),
    ∃ tag, MokTerms A cse D (odd3 r) P.C P.loc tag)

end WeakGlobalization.Signs

/-- Apply the earlier global identities to the actual ordered terms on each
simultaneous test, including its extra finite places. -/
def CriticalSumStatement : Prop :=
  ∀ {ι : Type j} [Fintype ι] {B : Signs ι} (A : B.Presentation.{j,x}) (cse : Regime)
    [Fintype (Signs.X A cse)] {N : Lifts.{x,c} (Signs.X A cse)} {F : Type f}
    (D : Family.{x,c,g,v,f,h,s,a,w,y,k,r,d,b,e} N F), D.Inputs →
    (Signs.ArthurCase.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,u',t',m,n,l,p,i,o,z} A cse D ∨
     Signs.MokCase.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,m,n,l,p,i,o,z} A cse D) →
    D.comparison.Summed

end Langlands.Endoscopy.Tempered
