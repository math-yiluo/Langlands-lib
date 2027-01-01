import Langlands.Endoscopy.CoTempered.ComponentColumnTest

/-! # One tested column per inducing occurrence -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification
universe u g r i o t v k a l

/-- For each inducing occurrence choose just one summand and supply
its scalar evidence and a two-column family on the same selection. -/
def ComponentColumnRows {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,r,o,a} V) {K : Option (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    (F : StarCommonField.{u,g,r,i,o,t,v,k,l} (L.table K) S)
    {x : Key K} {p : (L.table K).Presentation x} (N : p.Counts) : Prop :=
  ∀ d : ((L.table K).packet p.residual).Occ, ∃ (j : Fin p.t)
    (X : ComponentStandardRow F p j d) (Q : ComponentInducing X)
    (s : N.Summand (((L.table K).packet p.residual).label d))
    (Y : ComponentSelection (L.ops K) N Q s),
    ComponentScalarEvidence Y ∧ Nonempty (ComponentColumn Y)

/-- The columns yield the marked tests. The tests alone on a single
split count yield the distinguished action on every split count. -/
def ComponentColumnActionsStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    (F : StarCommonField.{u,g,r,i,o,t,v,k,l} (L.table K) S)
    {x : Key K} {p : (L.table K).Presentation x} (N : p.Counts),
    ((L.table K).packet x).MultiplicityFree → (L.ops K).Splitting p N →
    (ComponentColumnRows L F N → HasComponentStarTests L F N) ∧
    (HasComponentStarTests L F N → ∀ (M : p.Counts) (D : (L.ops K).Splitting p M),
      (L.ops K).Distinguished p M D)

end Langlands.Endoscopy.CoTempered
