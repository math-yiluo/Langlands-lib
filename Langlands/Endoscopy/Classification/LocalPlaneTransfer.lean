import Langlands.Endoscopy.Classification.LocalPlaneTraces

/-! # Transfer from the exchanged parameter of the Arthur plane -/

noncomputable section
set_option maxHeartbeats 1000000
namespace Langlands.Endoscopy.Classification
open Packet Index
open scoped Classical
universe u v w i g r o a l t
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable
namespace MatchingSum
variable {T : Type t} {p : T → Prop} (F : MatchingSum p)

theorem eval_valid {f g : T → ℂ} (h : ∀ x, p x → f x = g x) :
    F.eval f = F.eval g :=
  Finset.sum_congr rfl fun j _ => congrArg (F.coeff j * ·) (h _ (F.condition j))

theorem eval_weighted_sum {I : Type*} [Fintype I] (z : ℂ)
    (f : I → ℂ) (g : I → T → ℂ) (h : ∀ i, f i = F.eval (g i)) :
    z * ∑ i, f i = F.eval (fun x => z * ∑ i, g i x) := by
  simp only [h, eval, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem eval_weighted_product {I J : Type*} [Fintype I] [Fintype J] (z w : ℂ)
    (f : I → ℂ) (g : J → ℂ) (f' : I → T → ℂ) (g' : J → T → ℂ)
    (h : ∀ i j, f i * g j = F.eval (fun x => f' i x * g' j x)) :
    (z * ∑ i, f i) * (w * ∑ j, g j) =
      F.eval (fun x => (z * ∑ i, f' i x) * (w * ∑ j, g' j x)) := by
  have hp (a : I → ℂ) (b : J → ℂ) :
      (z * ∑ i, a i) * (w * ∑ j, b j) = (z * w) * ∑ i, ∑ j, a i * b j := by
    rw [mul_mul_mul_comm, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [hp]
  refine F.eval_weighted_sum (z * w) _ (fun i x => ∑ j, f' i x * g' j x) ?_
  intro i
  simpa only [one_mul] using F.eval_weighted_sum 1 (fun j => f i * g j)
    (fun j x => f' i x * g' j x) (h i)

end MatchingSum

variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    {x : Key K} {R : InfinitesimalData.{u,v,w,l} B.C}

theorem Side.plane_atKey {N : Multiset B.C.Block} (d : B.Side x N)
    {y : Key K} (e : d.key = y) {m : ℕ} (h : B.PlaneBlock d.factor.param m) :
    B.PlaneBlock (B.P y) m := by
  subst y
  rw [d.eq]
  exact h

theorem Transfers.product_atKeys (D : B.Transfers) (x : Key K) (s : A (B.P x).I)
    {y z : Key K} (e : (D.choice x s).pos.key = y) (e' : (D.choice x s).neg.key = z)
    (f : (D.E x s).Tests) :
    B.pointProduct (D.E x s) f =
      B.pointDistribution (B.P y) (B.packet y) 0 ((D.choice x s).pos.atKey e f.1).val *
      B.pointDistribution (B.P z) (B.packet z) 0 ((D.choice x s).neg.atKey e' f.2).val :=
  congrArg₂ (· * ·) ((D.choice x s).pos.point_atKey e f.1)
    ((D.choice x s).neg.point_atKey e' f.2)

namespace AubertFamily
variable (U : B.AubertFamily.{u,v,w,i,g,r,o,l} 2) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (x : Key K) (b : x.G.degree ≤ 2) (c : x.G.CoTempered x.ψ) (cl : Closed (n := 2) D x)

/-- The comparisons required for the Arthur plane and its ordered endoscopic
factors. All the rows use one family of models. -/
structure PlaneRows (M : B.Models) where
  duality : U.J = B.duality M
  main : (U.source x b c).PlaneComparison M 2
  pos : ∀ s, (U.source (D.choice x s).pos.key (cl s).1.1 (cl s).1.2).PlaneComparison M
    (if s = 0 then 2 else 0)
  neg : ∀ s, (U.source (D.choice x s).neg.key (cl s).2.1 (cl s).2.2).PlaneComparison M
    (if s = 0 then 0 else 2)

namespace PlaneRows
variable {U D x b c cl} {M : B.Models} (A : U.PlaneRows D x b c cl M)
include A

theorem principal (h : B.PlaneBlock (B.P x) 2)
    (old : D.PointECR1 (U.source x b c).swap.original)
    {T : Twisted D x} (hn : ∀ f, (D.L x).extendedTheta f = -T f)
    (hp : U.PrincipalTranspose D x b c T) : D.PointECR1 x := by
  let X := U.source x b c
  intro f t ht
  obtain ⟨F, hF, hv⟩ := hp f t ht
  rw [hn, hF, A.main.current_connected h A.duality t, show 2 / 2 = (1 : ℕ) by decide,
    pow_one, neg_one_mul]
  apply congrArg Neg.neg
  refine Eq.trans ?_ (F.eval_weighted_sum X.oldIndex
    (fun j => X.virtualTrace U.J j 0 t.val) (fun j p => X.oldTrace j p.2.val) hv).symm
  exact F.eval_valid fun p hmatch => (old _ _ hmatch).trans (X.old_plane_trace h 0 p.2.val)

theorem endoscopic (h : B.PlaneBlock (B.P x) 2)
    (hp : ∀ s, B.PlaneBlock (D.choice x s).pos.factor.param (if s = 0 then 2 else 0))
    (hm : ∀ s, B.PlaneBlock (D.choice x s).neg.factor.param (if s = 0 then 0 else 2))
    (old : D.PointECR2 (U.source x b c).swap.original)
    (he : U.EndoscopicTranspose D x b c cl) : D.PointECR2 x := by
  intro s f hf t ht
  let X := U.source x b c
  let d := D.choice x s
  let Y := U.source d.pos.key (cl s).1.1 (cl s).1.2
  let Z := U.source d.neg.key (cl s).2.1 (cl s).2.2
  obtain ⟨m, htests⟩ := he s
  let d₀ := D.choice X.swap.original m.rep
  obtain ⟨F, ha, hb⟩ := htests f hf t ht
  have hY := d.pos.plane_atKey rfl (hp s)
  have hZ := d.neg.plane_atKey rfl (hm s)
  have hsign : (-1 : ℂ) ^ ((if s = 0 then 2 else 0) / 2 : ℕ) *
      (-1 : ℂ) ^ ((if s = 0 then 0 else 2) / 2 : ℕ) = (-1 : ℂ) ^ (2 / 2 : ℕ) := by
    by_cases hs : s = 0 <;> simp [hs]
  rw [D.product_atKeys x s rfl rfl, (A.pos s).current_connected hY A.duality,
    (A.neg s).current_connected hZ A.duality, A.main.current_trace h A.duality s f hf,
    mul_mul_mul_comm, hsign]
  apply congrArg (_ * ·)
  refine (F.eval_weighted_product Y.oldIndex Z.oldIndex
    (fun j => Y.virtualTrace U.J j 0 (d.pos.atKey rfl t.1).val)
    (fun k => Z.virtualTrace U.J k 0 (d.neg.atKey rfl t.2).val)
    (fun j p => Y.oldTrace j (d₀.pos.atKey m.pos p.2.1).val)
    (fun k p => Z.oldTrace k (d₀.neg.atKey m.neg p.2.2).val) hb).trans ?_
  refine Eq.trans ?_ (F.eval_weighted_sum X.oldIndex
    (fun j => X.virtualTrace U.J j s f) (fun j p => X.oldTrace j p.1) ha).symm
  apply F.eval_valid
  intro p hmatch
  have hold := old m.rep p.1 hmatch.1 p.2 hmatch.2
  rw [D.product_atKeys _ _ m.pos m.neg, Y.old_plane_trace hY, Z.old_plane_trace hZ,
    X.old_plane_trace h] at hold
  exact hold

end PlaneRows
end AubertFamily
end PacketTable

namespace LocalSystem
open PacketTable.AubertFamily
variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W)

/-- Only the exchanged plane supplies character and multiplicity inputs. -/
theorem plane_of_rows (hend : (L.table none).TrivialEndpoint) :
    let G : Index (Quadratic W) := oddSO 1
    let x := G.key (plane W true)
    let B := L.table none
    let D := L.transfer none
    ∀ (U : B.AubertFamily.{u,v,w,i,g,r,o,l} 2) (c : x.G.CoTempered x.ψ)
      (cl : Closed (n := 2) D x) (M : B.Models) (T : Twisted D x),
      U.PlaneRows D x le_rfl c cl M →
      L.PointCharacter G (plane W false) →
      (B.packet (G.key (plane W false))).MultiplicityFree →
      U.Normalized D x T → U.PrincipalTranspose D x le_rfl c T →
      U.EndoscopicTranspose D x le_rfl c cl →
      (U.source x le_rfl c).Prescribed U.J ∧ (B.packet x).MultiplicityFree ∧
        L.PointCharacter G x.ψ ∧ L.ArthurTrace ∧
        ∀ f, (D.L x).extendedTheta f = -T f := by
  intro G x B D U c cl M T A hOld hFree hn hp he
  let X := U.source x le_rfl c
  obtain ⟨hswap, hβ, _⟩ := L.arthurSigns X U.J
  have e : X.swap.original = G.key (plane W false) :=
    congrArg (fun φ => G.key φ) hswap
  obtain ⟨h, _, hsign, hs⟩ := L.arthurShape hend
  have hT : ∀ f, (D.L x).extendedTheta f = -T f := fun f => by
    rw [hn f, hβ, neg_one_mul]
  have h1 : D.PointECR1 X.swap.original := e.symm ▸
    (show D.PointECR1 (G.key (plane W false)) from hOld.2.1)
  have h2 : D.PointECR2 X.swap.original := e.symm ▸
    (show D.PointECR2 (G.key (plane W false)) from hOld.2.2)
  have hc : L.PointCharacter G x.ψ :=
    ⟨⟨L.presents none x, fun j s => .inl (hsign j s)⟩, A.principal h h1 hT hp,
      A.endoscopic h (fun s => (hs s).2.2.1) (fun s => (hs s).2.2.2) h2 he⟩
  refine ⟨A.main.prescribed h A.duality, A.main.multiplicityFree ?_, hc,
    L.arthurTrace hend hc, hT⟩
  change (B.packet X.swap.original).MultiplicityFree
  rw [e]
  exact hFree

end LocalSystem
end Langlands.Endoscopy.Classification
