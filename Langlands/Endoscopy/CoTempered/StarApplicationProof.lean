import Langlands.Endoscopy.CoTempered.StarApplication

/-! # Application of scalar induction to all distinguished summands -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter PacketCoordinates MainDiagram
open scoped Classical
universe u g r i o w t v k a l e h f b j m n s z n₁ f₁ j₁ q d

namespace StarApplication

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x y : Key K}

private theorem single {n : ℕ} (f : Fin n → ℕ) (h : n = 1) (j : Fin n) :
    (List.ofFn f).sum = f j := by
  subst n
  fin_cases j
  simp

private theorem residual_lt (p : B.Presentation x) (one : p.t = 1) :
    p.residual.G.degree < x.G.degree := by
  rw [p.balance, single _ one ⟨0, by omega⟩]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (by decide)
    (Nat.mul_pos (B.C.lPos _) (B.C.arthurPos _)))

private theorem good_lt {p : B.Presentation x} {q : B.Presentation y} (h : GoodPart p q)
    (bad : (B.P p.residual).bad ≠ 0) : y.G.degree < x.G.degree := by
  have lt : q.residual.G.degree < p.residual.G.degree := by
    rw [← B.degree, ← B.degree, h.part]
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero bad
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hc
    have pos : 0 < B.C.dim c := Nat.mul_pos (B.C.lPos _) (B.C.arthurPos _)
    simp only [ECR.Parameter.blocks, ECR.Catalog.expand, ECR.Catalog.dimension, hs,
      Multiset.map_add, Multiset.map_cons, Multiset.sum_add, Multiset.sum_cons]
    omega
  let j : Fin p.t := ⟨0, h.one.symm ▸ Nat.zero_lt_one⟩
  let k : Fin q.t := ⟨0, h.one'.symm ▸ Nat.zero_lt_one⟩
  rw [p.balance, q.balance, single _ h.one j, single _ h.one' k, h.block j k]
  exact Nat.add_lt_add_right lt _

end StarApplication

set_option maxHeartbeats 3000000 in
theorem starApplication : StarApplicationStatement.{u,g,r,i,o,w,t,v,k,a,l,e,h,f,b,j,m,n,s,z,n₁,f₁,j₁,q,d} := by
  intro lem V _ _ L G hp ht hb U ha A Y _ _ ρ M ground Λ S dom W dec H
  have row := lem.swap L G hp ht hb U ha
  have co (x : Key G.extension) (hx : InRange G x) (p : (L.table G.extension).Presentation x) :
      p.residual.G.CoTempered p.residual.ψ := by
    obtain ⟨Z, _⟩ := H.swap x hx p
    exact Z.co
  obtain ⟨cat, li⟩ := lem.catalog A M ground
  obtain ⟨steps⟩ := lem.branches lem.steps lem.initial lem.shape lem.direct lem.jacquet.2
    lem.jacquet.1 L G U ha hp S W dom li co H.rows
  have diagram (x : Key G.extension) (hx : InRange G x) (p : (L.table G.extension).Presentation x)
      (one : p.t = 1) (N : p.Counts) (real : (L.ops G.extension).Realizes p N) :
      Nonempty (StarStage.{u,g,r,i,o,w,t,v,k,a,l,max o t,e,h,f,b,j,m,n} L p N) := by
    obtain ⟨I⟩ := H.presentation x hx p one N real
    refine ⟨⟨Λ, S, W, starScope L G dom, cat, steps, I.inducing, I.source, I.existence,
      ?_, ?_, ?_⟩⟩
    · intro z Q good
      have ho : starScope L G dom Q.mark := ⟨hx, I.pure z Q good⟩
      exact ⟨ho, H.weil Q.mark ho good⟩
    · intro z Q bad
      obtain ⟨D⟩ := I.deletion z Q bad
      refine ⟨⟨D.P, H.range, fun {n} => (lem.reducible Q.X.factors.F Q.X.factors.E n).1,
        D.induced, D.endpoint, ?_⟩⟩
      intro Z
      have lt := (StarApplication.good_lt Z.part bad).trans_le hx.bound
      have ho : starScope L G dom Z.Y := ⟨⟨Or.inr lt, Z.ambientCo⟩, D.domain Z⟩
      exact ⟨ho, H.weil Z.Y ho Z.pure⟩
    · intro z Q
      have lt := (StarApplication.residual_lt p one).trans_le hx.bound
      have mf := (row p.residual lt.le (co x hx p) (Or.inr lt)).1
      refine lem.refined lem.lemmas.one lem.duality lem.regular L Q.mark Q.paired ?_
        (H.normalized x hx p).1 mf (I.refined z Q)
      rw [Q.index]
      exact Q.operator
  constructor
  · intro x hx p one N real C
    obtain ⟨E⟩ := diagram x hx p one N real
    exact (lem.tests lem.lemmas L G hp p N hx.1 real E).2 C (row x hx.bound hx.2 hx.1).1
  · exact lem.assembly L G hp ht hb U ha A ⟨H.charts, H.factors, H.normalized, H.swap, diagram⟩

end Langlands.Endoscopy.CoTempered
