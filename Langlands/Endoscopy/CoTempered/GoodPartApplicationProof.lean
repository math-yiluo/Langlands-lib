import Langlands.Endoscopy.CoTempered.GoodPartApplication
import Langlands.Endoscopy.CoTempered.GoodPartReductionProof
import Langlands.Endoscopy.Parameter.CompleteReducibilityProof
import Langlands.Endoscopy.Parameter.SumGammaProof

/-! # Strict decrease when the inducing parameter has blocks of other type -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne StandardParameter StandardModules
open Langlands.VirtualRepresentation.Weil Filter _root_.Topology
open scoped Classical

universe u g r i o t v k a l e w

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {D : StarData.{u,g,r,i,o}} {T : StarKeyData D B p}
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} {R : J.Operators}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {N : p.Counts} {j : N.Occ}

theorem GoodPartImage.strict {Q : StarMarked R S T N j} {P : RemovedParameters Q}
    (A : GoodPartImage.{u,g,r,i,o,t,v,k,a,l,e,w} Q P) (h : (B.P p.residual).bad ≠ 0) :
    A.X.factors.n < D.factors.n := by
  have hp : 0 < B.C.dimension (B.P p.residual).bad :=
    Nat.pos_of_ne_zero fun hz => h (blocks_eq_zero_of_dimension_eq_zero (B := B) _ hz)
  have deg := A.U.degree₀
  rw [← deg, ← T.degree₀, ← B.degree, ← B.degree, A.part.part]
  change B.C.dimension _ < B.C.dimension ((B.P p.residual).bad +
    Finset.univ.val.map (B.P p.residual).block + (B.P p.residual).bad.map B.C.dualConj)
  simp only [ECR.Catalog.dimension, Multiset.map_add, Multiset.sum_add] at hp ⊢
  omega

theorem goodPartApplicationOf (hγ : SumGammaStatement.{u,u}) (hc : CompleteReducibilityStatement.{u}) :
    GoodPartApplicationStatement.{u,g,r,i,o,t,v,k,a,l,e,w} := by
  intro V _ _ K B x p D T J R Λ S N j Q models
  by_cases pure : (B.P p.residual).bad = 0
  · exact .inl pure
  obtain ⟨Z⟩ := models pure
  refine .inr ⟨Z,?_⟩
  rcases goodPartReduction hγ Q Z.P Z.range Z.catalog
      (fun {_} => (hc D.factors.F D.factors.E _).1) Z.induced Z.endpoint with ha | h
  · obtain ⟨A⟩ := ha
    exact .inl ⟨A,A.strict pure,A.equation⟩
  · exact .inr h

theorem goodPartApplication : GoodPartApplicationStatement.{u,g,r,i,o,t,v,k,a,l,e,w} :=
  goodPartApplicationOf Parameter.sumGamma Parameter.completeReducibility

end Langlands.Endoscopy.CoTempered
