import Langlands.Endoscopy.Classification.LocalPlaneExchange
import Langlands.Endoscopy.Classification.LocalPlaneSides
import Langlands.Endoscopy.Classification.LocalAubertTranspose

/-! # Alignment of the ordinary endoscopic plane with its exchange -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind Packet Index Langlands.Weil.Local PacketTable.AubertFamily
open scoped Classical
universe u v w i g r o a l

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W]
    {B : PacketTable.{u,v,w,i,g,r,o} (W := W) none}
    {x y : Key (W := W) none}

private theorem endpoint_eq (hx : x.G = oddSO 0) (hy : y.G = oddSO 0) : x = y := by
  obtain ⟨G, hG, φ⟩ := x
  obtain ⟨H, hH, ψ⟩ := y
  change G = oddSO 0 at hx
  change H = oddSO 0 at hy
  subst G H
  have he : φ = ψ := by
    apply Subtype.ext
    have aux (c c' : AClass nonarchimedean W 0) : c = c' := by
      induction c using Quotient.inductionOn with
      | _ ρ =>
        induction c' using Quotient.inductionOn with
        | _ τ =>
          have hh : ρ = τ := by
            apply Subtype.ext
            apply MonoidHom.ext
            intro z
            apply Units.ext
            ext j
            exact Fin.elim0 j
          rw [hh]
    exact aux _ _
  subst ψ
  rfl

theorem Swap.original_congr (d : B.Swap x) (q : B.Swap y) (h : x = y) :
    d.original = q.original := by
  subst y
  have hφ : d.φ = q.φ := by
    apply Subtype.ext
    rw [← swapClass_swapClass d.φ.val, d.swapped, ← q.swapped, swapClass_swapClass]
  exact congrArg (fun φ => Key.mk x.G x.field_eq φ) hφ

variable (M : B.OrdinaryCatalog) {N N' : Multiset B.C.Block}

theorem Side.exchange_key (q : B.Swap x) (d : B.Side x N) (e : B.Side q.original N')
    (r : B.Swap d.key) (hk : x.G.kind = .oddSO) (hd : x.G.degree = 2)
    (ss : SemisimpleParameters (W := W) none) (hp : ∀ z, B.Presents z)
    (ho : d.OrdinaryOdd M) (he : e.key.G.kind = .oddSO)
    (ht : e.factor.eta = d.factor.eta)
    (pair : (N = (B.P x).blocks ∧ N' = (B.P q.original).blocks) ∨ (N = 0 ∧ N' = 0)) :
    e.key = r.original := by
  have heo : e.OrdinaryOdd M := by
    refine ⟨he, fun h => ?_⟩
    rw [ht]
    apply ho.2
    rcases pair with p | p
    · exact p.1
    · have hh : B.C.dimension (B.P q.original).blocks = 2 := (B.degree _).trans hd
      rw [← h, p.2] at hh
      simp [ECR.Catalog.dimension] at hh
  rcases pair with ⟨p, p'⟩ | ⟨p, p'⟩
  · exact (e.whole_eq M heo ss hp hk p').trans
      (q.original_congr r (d.whole_eq M ho ss hp hk p).symm)
  · exact endpoint_eq (e.empty_odd M heo p') (d.empty_odd M ho p)

namespace Swap
variable (q : B.Swap x) (D : B.Transfers.{u,v,w,i,g,r,o,a})

/-- The exchanged choices are odd orthogonal and use exactly the same
ordered pair of twisting characters at the specified representative. -/
def PlaneTwists : Prop := ∀ s,
  let d := D.choice x s
  let e := D.choice q.original (q.planeRepOf s)
  e.pos.key.G.kind = .oddSO ∧ e.neg.key.G.kind = .oddSO ∧
    e.pos.factor.eta = d.pos.factor.eta ∧ e.neg.factor.eta = d.neg.factor.eta

end Swap
end PacketTable

namespace LocalSystem
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F)) (M : (L.table none).OrdinaryCatalog)
    (U : (L.table none).AubertFamily.{u,v,w,i,g,r,o,l} 2)

set_option maxHeartbeats 900000 in
def planeAlignment (ho : L.OrdinaryPlane M) :
    let x := (oddSO 1).key (plane (localWeilGroup F) true)
    let D := L.transfer none
    ∀ (c : x.G.CoTempered x.ψ) (cl : Closed (n := 2) D x),
      (U.source x le_rfl c).swap.PlaneTwists D →
      ∀ s, U.Alignment D x le_rfl c cl s := by
  intro x D c cl ht s
  let B := L.table none
  let q := (U.source x le_rfl c).swap
  let d := D.choice x s
  let e := D.choice q.original (q.planeRepOf s)
  have h : B.PlaneBlock (B.P x) 2 := L.arthur_block.choose_spec.2.2.2.2.2
  obtain ⟨ha, hb⟩ := B.plus_minus h s
  obtain ⟨ha', hb'⟩ := q.planeRepOf_factors (L.presents none _) (arthur_not_tempered _) rfl s
  obtain ⟨hp, hn⟩ := ho s
  obtain ⟨hp', hn', tp, tn⟩ := ht s
  have ss := PacketTable.semisimpleParameters_base F
  refine ⟨q.planeRepOf s, q.planeRepOf_quotient h s, ?_, ?_, tp, tn⟩
  · apply d.pos.exchange_key M q e.pos _ rfl rfl ss (L.presents none) hp hp' tp
    by_cases hs : s = 0
    · exact .inl ⟨(ha hs).1, (ha' hs).1⟩
    · exact .inr ⟨(hb hs).1, (hb' hs).1⟩
  · apply d.neg.exchange_key M q e.neg _ rfl rfl ss (L.presents none) hn hn' tn
    by_cases hs : s = 0
    · exact .inr ⟨(ha hs).2, (ha' hs).2⟩
    · exact .inl ⟨(hb hs).2, (hb' hs).2⟩

end LocalSystem
end Langlands.Endoscopy.Classification
