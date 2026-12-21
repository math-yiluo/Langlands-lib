import Langlands.Endoscopy.CoTempered.JacquetRun
import Langlands.Endoscopy.CoTempered.JacquetWord

/-! # Comparing the two marked summands using an embedding with specified tail -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR.NegativeExtraction
open Langlands.MoeglinWaldspurger.Derivation Langlands.Classification.LeftCuspidalDerivative
open SmoothRep
open scoped Classical
universe u g r i o w t v k a l h f q j

/-- An embedding of `a` into the ordered negative product with tail `b`, in
coordinates in which the one-step Jacquet operators are `N`. -/
structure JacquetEmbedding {U : Type j} (N : ℕ → Module.End ℕ (U →₀ ℕ)) (a b : U)
    (d k s : ℕ) where
  p : ℕ
  [prime : Fact p.Prime]
  F : PadicField.{f} p
  P : F.TopologicalData
  ρ : P.CuspidalDatum.{max f q,f}
  x : ℝ
  z : ℤ
  offset : 2 * (x + (z : ℝ)) + (d : ℝ) = 1
  G : ℕ → LocalGroup.{f}
  [ng : ∀ n, NonarchimedeanGroup (G n).X]
  line : Line F P ρ x G U
  n : ℕ
  D : GLObject.{f,q} F P n
  finite : letI := P.topology; D.HasFiniteLength
  π : GroupObject.{f,q} G (powerRank ρ.rank k (powerRank ρ.rank s n))
  start : π.IsIrreducible
  last : (line.induce n D).IsIrreducible
  source : line.name _ (irreducibleIsoClass π start) = a
  target : line.name _ (irreducibleIsoClass _ last) = b
  bound : ℕ
  fits : powerRank ρ.rank k (powerRank ρ.rank s n) ≤ bound
  reads : line.Reads bound N (fun e => d ≤ e ∧ e ≤ d+2*s ∧ e % 2 = d % 2)
  sub : IsSubrepresentation π (line.induce _ (JacquetWord.product F P ρ x D z k s))

/-- Derive the two same-type marking comparisons for the actual packet cases.
Only the odd empty branch needs an embedding. -/
def JacquetMarksStatement : Prop :=
  JacquetWordStatement.{f,q,max (r+1) g v} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c b : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀) (T : JacquetTable B W)
    (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L)
    (E : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} b.blocks T.L)
    (L : JacquetRun T C.ρ) (A : JacquetAmbient c T D) (A' : JacquetAmbient b T E)
    (H : A.Laws) (H' : A'.Laws), (A.setting H).Inputs → (A'.setting H').Inputs →
    L.Transport c b C D E →
    let empty := ∀ e, (c.X.block,e) ∉ c.X.φ₀
    let embed := fun k s => ¬Even c.X.D.b → empty →
      Nonempty (JacquetEmbedding.{f,q,_} L.N c.ambientClass b.ambientClass C.d k s)
    let s := (C.t-C.d)/2
    ∃ (M : JacquetMark.{u,g,r,i,o,w,max o t,o} T.system c.X D.occ)
      (M' : JacquetMark.{u,g,r,i,o,w,max o t,o} T.system b.X E.occ),
      (C.CaseA → embed C.m s → ¬Even c.X.D.b → empty →
        ∀ τ, T.system.ascend C.ρ C.d (M.T.dual M.summand) s = some τ →
          τ = M'.T.dual M'.summand) ∧
      (C.CaseB → T.Previous → embed (C.m-1) 0 → ¬Even c.X.D.b → empty →
        T.spectrum.prev C.ρ C.d (M.T.dual M.summand) = some (M'.T.dual M'.summand))

end Langlands.Endoscopy.CoTempered
