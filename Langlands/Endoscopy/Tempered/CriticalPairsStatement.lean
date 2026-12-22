import Langlands.Endoscopy.Tempered.CriticalReadoutStatement
import Langlands.Endoscopy.Tempered.CriticalLabelsStatement
import Langlands.Endoscopy.Tempered.ProjectedWeakWithCompanionsStatement

/-! # Selecting the restricted comparison pairs -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Simultaneous MokComponents

universe j x c g v f h s a w y k r d b e u t u' t' m n l p i o z U V

namespace WeakGlobalization.Signs
variable {ι : Type j} [Fintype ι] {B : Signs ι} (A : B.Presentation.{j,x}) (cse : Regime)
    {N : Lifts.{x,c} (X A cse)} {F : Type f}
    (D : Family.{x,c,g,v,f,h,s,a,w,y,k,r,d,b,e} N F)

/-- The comparison and product inputs at the actual number of constituents.
The two singleton rows use opposite members of the coupled comparison. -/
def ArthurPairs : Prop :=
  (cse = .regular → 2 ≤ Fintype.card ι →
    ∃ P : ArthurSummed.EllipticPair.{u,t,m,n,l,p,i,o,z},
      ArthurProducts.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,U,V} A cse D P.C) ∧
  (cse = .regular → Fintype.card ι = 1 →
    ∃ P : ArthurSummed.DoubledPair.{u,t,u',t',m,n,l,p,i,o,z},
      ArthurProducts.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,U,V} A cse D P.C) ∧
  (cse = .symplecticDouble → Fintype.card ι = 1 →
    ∃ P : ArthurSummed.DoubledPair.{u',t',u,t,m,n,l,p,i,o,z}, P.Cv.Generic ∧
      ArthurProducts.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,U,V} A cse D P.Cv) ∧
  ((cse = .symplecticDouble ∧ 2 ≤ Fintype.card ι) ∨
    (cse = .orthogonalTriple ∧ 1 ≤ Fintype.card ι) →
    ∃ P : ArthurSummed.ExceptionalPair.{u,t}, P.C.Generic ∧
      ArthurProducts.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,U,V} A cse D P.C)

/-- The unitary input may be given separately for each admissible enumeration.
In the second case the first position is omitted from the determinant labels. -/
def MokPairs : Prop :=
  (cse = .regular → ∀ q R : ℕ, Fintype.card ι = R → Fintype.card {i // B.mult i = 2} = q →
    1 ≤ q → q ≤ R → 2 ≤ R → ∀ tag : Fin R ≃ ι,
    (∀ i, B.mult i = 2 ↔ ∃ k, tag k = i ∧ k.val < q) → B.MokLabels (odd1 q R) tag →
    ∃ P : MokSummed.EllipticPair.{u,t,m,n,l,p,i,o,z} q R,
      MokProducts.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,U,V} A cse D (odd1 q R) P.C P.loc tag) ∧
  (cse = .regular → Fintype.card ι = 1 → Fintype.card {i // B.mult i = 2} = 1 →
    ∀ tag : Fin 1 ≃ ι, (∀ i, B.mult i = 2 ↔ ∃ k, tag k = i ∧ k.val < 1) →
    B.MokLabels (odd1 1 1) tag → ∃ P : MokSummed.DoubledPair.{u,t,m,n,l,p,i,o,z},
      MokProducts.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,U,V} A cse D (odd1 1 1) P.C P.loc tag) ∧
  (cse = .symplecticDouble → Fintype.card ι = 1 → ∀ tag : Fin 1 ≃ ι,
    B.MokLabels (odd2 1) (fun k => tag k.val) →
    ∃ P : MokSummed.DoubledPair.{u,t,m,n,l,p,i,o,z},
      MokProducts.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,U,V} A cse D (odd2 1) P.Cv P.locV
        (fun k => tag k.val)) ∧
  (cse = .symplecticDouble → ∀ R : ℕ, Fintype.card ι = R → 2 ≤ R → ∀ tag : Fin R ≃ ι,
    B.MokLabels (odd2 R) (fun k => tag k.val) → ∃ P : MokSummed.ExceptionalPair.{u,t} (odd2 R),
      MokProducts.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,U,V} A cse D (odd2 R) P.C P.loc
        (fun k => tag k.val)) ∧
  (cse = .orthogonalTriple → ∀ R : ℕ, Fintype.card ι = R → ∀ hR : 1 ≤ R, ∀ tag : Fin R ≃ ι,
    B.mult (tag ⟨0,hR⟩) = 3 → B.MokLabels (odd3 R) tag →
    ∃ P : MokSummed.ExceptionalPair.{u,t} (odd3 R),
      MokProducts.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,U,V} A cse D (odd3 R) P.C P.loc tag)

end WeakGlobalization.Signs

/-- Recover the original cases off the companion range, and the matching
companion on the remaining range, separately for both series. -/
def CriticalPairsStatement : Prop :=
  CriticalLabelsStatement.{j} →
  CriticalReadoutStatement.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,U,V} →
  Langlands.Stabilization.StandardModel.CriticalComponentsStatement.{U,V,j} →
  Langlands.Stabilization.StandardModel.ComponentSignsStatement.{U,V,j} →
  Langlands.Stabilization.StandardModel.TorusEllipticStatement.{j} →
  ∀ {ι : Type j} [Fintype ι] {B : Signs ι} (A : B.Presentation.{j,x}) (cse : Regime)
    {N : Lifts.{x,c} (Signs.X A cse)} {F : Type f}
    (D : Family.{x,c,g,v,f,h,s,a,w,y,k,r,d,b,e} N F), B.Pattern cse →
    let lone := cse = .symplecticDouble ∧ Fintype.card ι = 1
    (Signs.ArthurPairs.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,u',t',m,n,l,p,i,o,z,U,V} A cse D →
      (¬ lone → Signs.ArthurCase.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,u',t',m,n,l,p,i,o,z} A cse D) ∧
      (lone → Signs.ArthurCompanion.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,u',t',m,n,l,p,i,o,z} A cse D)) ∧
    (B.special = false → Signs.MokPairs.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,m,n,l,p,i,o,z,U,V} A cse D →
      (¬ lone → Signs.MokCase.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,m,n,l,p,i,o,z} A cse D) ∧
      (lone → Signs.MokCompanion.{j,x,c,g,v,f,h,s,a,w,y,k,r,d,b,e,u,t,m,n,l,p,i,o,z} A cse D))

end Langlands.Endoscopy.Tempered
