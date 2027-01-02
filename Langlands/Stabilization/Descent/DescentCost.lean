import Langlands.Stabilization.Descent.DescentOccurrence
import Langlands.Stabilization.Descent.DescentSelected

/-! # The cost step from selected auxiliary occurrences -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500

namespace Langlands.Stabilization.Descent

open Langlands.Global DescentSimultaneous DescentCoverage DescentMaximal DescentSeparation
open Endoscopy.Nonstandard Nonstandard Nonstandard.Local
open scoped Nonstandard.Local Classical

universe v w v' w' u r c f g t z
universe i j k l m o x y b e h a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7

namespace DescentCost

/-- The statements that turn a selected calculation into a decomposition. -/
structure Inputs : Prop where
  rank : DescentRankStatement
  bound : NonstandardBoundStatement
  strict : DescentStrictStatement
  subsystem : DescentSubsystemStatement.{r}
  coverage : DescentCoverageStatement.{v,w,v',w',u,r}
  selectedInputs : DescentSelected.Inputs.{r,c,f,g}
  selected : DescentSelectedStatement.{r,c,f,g}
  occurrence : DescentOccurrenceStatement.{v,w,v',w',u,r,
    i,j,k,l,m,o,x,y,b,e,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7}
  diagram : NonstandardDiagramProductStatement

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

/-- The geometry of one leaf is tied to the presentation at that leaf. -/
def Selected (H : Hosts.{v,w,v',w',u,r}) (M : Presentations.{r})
    {A B : Pinned F} {T : Triple A B} (R : Presentation.{r} T V) : Prop :=
  ∃ (X : Calculation R M) (D : Diagram X.rest), DescentSelected.Children X D ∧
    DescentSelected.Data.{r,c,f,g} X D ∧ Realized H ⟨V, X.L.system, X.L.index⟩

/-- Factorizations before applying the exceptional comparison. Costs at the
leaves follow from the bound at the root and the product and rescaling laws. -/
inductive Reduction (H : Hosts.{v,w,v',w',u,r}) (M : Presentations.{r}) (n : ℕ) :
    ∀ {A B : Pinned F} {T : Triple A B}, Presentation.{r} T V → Prop where
  | smaller {A B : Pinned F} {T : Triple A B} (good : GoodPlaces T V) (lt : inductionBound T < n) :
      Reduction H M n (M.atTriple F A B T V good)
  | diagonal {A : Pinned F} {T : Triple A A} {P : Pins V} {U : Ordinary.{r} A V}
      (C : Chart U P) (D : Comparison P P)
      (s : ∀ v, ∃ i : Specialization T (D.triple v),
        i.first.group = C.identify v ∧ i.second.group = C.identify v)
      (l : D.LocalConditions) (g : C.GermConditions)
      (haar : D.dh = D.dg) (fixed : ∀ v X, (D.triple v).lieMap X = X)
      (finite : ∀ H, C.Represents D.dg H → FiniteSlices D.first H) :
      Reduction H M n (T := T) ⟨U, U, P, P, C, C, D, s, l, g, g⟩
  | auxiliary {A B : Pinned F} {T : Triple A B} {R : Presentation.{r} T V}
      (leaf : Selected.{v,w,v',w',u,r,c,f,g} H M R) : Reduction H M n R
  | enlarged {A B : Pinned F} {T : Triple A B} {R : Presentation.{r} T V}
      {S : Finset (Place F)} (P : Presentation.{r} T S) (leaf : Selected.{v,w,v',w',u,r,c,f,g} H M P)
      (expansion : Presentation.ExpansionTo.{i,j,k,l,m,o,x,y,b,e,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7,r}
        P R M) : Reduction H M n R
  | rescale {A B : Pinned F} {T : Triple A B} {R : Presentation.{r} T V}
      (good : GoodPlaces T V) (k m : ℕ) (dims : ∀ v, RegularDimensions (R.Q v) k m)
      (geom : ∀ X : R.Rescaling, X.Normalized → X.Geometric)
      (part : ∀ X : R.Rescaling, X.Normalized → GoodPlaces X.globalTriple V →
        inductionBound X.globalTriple = inductionBound T →
        ∀ (e : X.RowsExist) (l : (X.comparison e).LocalConditions),
          Reduction H M n (X.rebuild e l)) : Reduction H M n R
  | product {A B C D G J : Pinned F} {T : Triple A B} {S : Triple C D} {U : Triple G J}
      {R : Presentation.{r} T V} {L : Presentation.{r} S V} {W : Presentation.{r} U V}
      (i : Bound.Factor T U) (j : Bound.Factor S U)
      (cover : ∀ k, k ∈ Set.range i.vertex ∨ k ∈ Set.range j.vertex)
      (p : R.Product L W) (reg : p.Regular)
      (first : Reduction H M n R) (second : Reduction H M n L) : Reduction H M n W

/-- Reductions are only needed at the new cost, for the chosen presentations. -/
def AtCost (H : Hosts.{v,w,v',w',u,r}) (M : Presentations.{r}) (n : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A B : Pinned F) (T : Triple A B),
    inductionBound T = n → ∀ (V : Finset (Place F)) (good : GoodPlaces T V),
      Reduction.{v,w,v',w',u,r,c,f,g,i,j,k,l,m,o,x,y,b,e,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7}
        H M n (M.atTriple F A B T V good)

end DescentCost

open DescentCost DescentSpectral

/-- Derive the cost step from reductions and solve the simultaneous induction
under the separate host hypotheses. -/
def DescentCostStatement : Prop :=
  Inputs.{v,w,v',w',u,r,c,f,g,i,j,k,l,m,o,x,y,b,e,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7} →
  ∀ (H : Hosts.{v,w,v',w',u,r}) (M : Presentations.{r}),
    (∀ n, H.Ready n → ∀ {F : Type} [Field F] [NumberField F]
      {A B : Pinned F} {T : Triple A B} {V : Finset (Place F)} (R : Presentation.{r} T V),
        inductionBound T ≤ n →
        Reduction.{v,w,v',w',u,r,c,f,g,i,j,k,l,m,o,x,y,b,e,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7} H M n R →
        Presentation.Decomposition.{i,j,k,l,m,o,x,y,b,e,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7,r}
          M n R) ∧
    (∀ n, H.Ready n →
      AtCost.{v,w,v',w',u,r,c,f,g,i,j,k,l,m,o,x,y,b,e,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7} H M n →
      Presentations.Factored.{i,j,k,l,m,o,x,y,b,e,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7,r} M n) ∧
    (DescentSimultaneousStatement.{v,w,v',w',u,r,t,z,i,j,k,l,m,o,x,y,b,e,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7,r} →
      DescentResidualStatement.{r} → DescentSpectralStatement.{v,w,v',w',u,r,t,z} →
      NonstandardFactorizationStatement.{i,j,k,l,m,o,x,y,b,e,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7,r} →
      (∀ {F : Type} [Field F] [NumberField F] (C : Host.{v,w,v',w',u,r} F),
        C ∈ H.family F → M.Below (DescentRank.limit C.X) → H.Prior C.X →
        Host.Premises.{v,w,v',w',u,r,t,z} C) →
      (∀ n, M.Below n → H.Ready n →
        AtCost.{v,w,v',w',u,r,c,f,g,i,j,k,l,m,o,x,y,b,e,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7} H M n) →
      H.All ∧ ∀ n, M.Below n)

end Langlands.Stabilization.Descent
