import Langlands.Endoscopy.Classification.ComponentAverages
import Langlands.Endoscopy.Classification.SampleEvaluation

/-! # The test component seen by a translated GL sum -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Langlands.Global GlobalPacket Packet Parameter.GlobalGL Parameter.LocalKind
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u v w i g r o a b c d e l m

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)

def partTest (p : ZMod 2) (f : B.S.Test (B.P x).group) : B.S.Test (B.P x).group :=
  ⟨_, (B.splitComponentTests x).restrict f p⟩

theorem partTest_support (p : ZMod 2) (f : B.S.Test (B.P x).group) :
    B.S.OnComponent p (B.partTest x p f) := fun _ h => ite_eq_right h

theorem partTest_trace (π : B.S.Irr (B.P x).group) (f : B.S.Test (B.P x).group) :
    B.S.theta (B.P x).group π f =
      B.S.theta (B.P x).group π (B.partTest x 0 f) +
      B.S.theta (B.P x).group π (B.partTest x 1 f) := by
  refine (B.splitComponentTests x).add _ _ _ ?_ π
  intro y
  change f.val y = (if B.S.component (B.P x).group y = 0 then f.val y else 0) +
    (if B.S.component (B.P x).group y = 1 then f.val y else 0)
  have bits : ∀ p : ZMod 2, p = 0 ∨ p = 1 := by decide
  rcases bits (B.S.component _ y) with h | h <;> simp [h]

variable {B x} {E : Type e} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {τ : E ≃+* E} {s : Blocks τ} {φ : Components (fixedData τ) nonarchimedean x.G.Weil}
    (M : B.PlaceMatch x s φ)

theorem PlaceMatch.replicate_det (a : A s.Index) :
    (B.P x).family.det (M.localization.replicate a) = s.family.det a := by
  change (∑ j, a (M.parent j) * ((B.P x).family.dim j : ZMod 2)) =
    ∑ i : s.Index, a i * (i.val.degree : ZMod 2)
  refine Fintype.sum_equiv M.parent _ _ fun j => ?_
  have hd : (B.P x).family.dim j = (M.parent j).val.degree := congrArg Sigma.fst (M.label j)
  rw [hd]

namespace Transfers.DiscreteSamples
variable {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    (C : D.DiscreteSamples.{u,v,w,i,g,r,o,a,b,c,d} x)

theorem vector_part (he : B.C.kind (B.P x).group = .evenO)
    (a : A (B.P x).I) (p : ZMod 2) (hp : (B.P x).family.det a = p)
    (f : B.S.Test (B.P x).group) :
    (C.cuts a).sourceVector f = (C.cuts a).sourceVector (B.partTest x p f) := by
  have ho : B.S.OnComponent ((B.P x).family.det a + 1) (f - B.partTest x p f) := by
    rw [hp]
    intro y hy
    have bits : ∀ u v : ZMod 2, u = v ∨ u = v + 1 := by decide
    change f.val y - (if B.S.component _ y = p then f.val y else 0) = 0
    rw [ite_eq_left ((bits _ _).resolve_right hy),sub_self]
  funext δ
  have h := congrFun (C.opposite he a _ ho) δ
  simp only [OrderedCuts.sourceVector, map_sub, Pi.zero_apply] at h
  exact sub_eq_zero.mp h

variable (Z : ZeroTraceRows.{u,v,w,i,g,r,o,a,l,m} (C.cuts 0)) (hk : D.PrincipalKernel x)
    (lower : ∀ y : Key K, y.G.degree < x.G.degree → D.ECR1 y)
    (gl : s.family.Full → B.S.Test (B.P x).group → ℂ)
    (ev : ∀ y f, C.Evaluates (M.localization.full y) f (gl y f))
include Z hk lower ev

theorem gl_part (he : x.G.kind = .evenO) (a : A s.Index) (f : B.S.Test (B.P x).group) :
    gl (s.family.centralRelations.mkQ a) f =
      gl (s.family.centralRelations.mkQ a) (B.partTest x (s.family.det a) f) := by
  let y := s.family.centralRelations.mkQ a
  let q := M.localization.full y
  let t := representative B x q
  have kind : B.C.kind (B.P x).group = .evenO := by rw [B.kind, B.group_eq, he]
  have hdet : (B.P x).family.det t = s.family.det a := by
    refine Eq.trans ?_ (M.replicate_det a)
    exact congrArg ((B.P x).family.evenDet (C.parity kind))
      (representative_eq (B := B) (x := x) q)
  let k := B.partTest x (s.family.det a) f
  obtain ⟨p,hp⟩ := ev y f
  have h : C.Evaluates q k (gl y f) :=
    ⟨{p with vector := (C.vector_part kind t _ hdet f).symm.trans p.vector}, hp⟩
  exact ((C.evaluates_iff Z hk lower q k _).mp h).trans
    ((C.evaluates_iff Z hk lower q k _).mp (ev y k)).symm

/-- Every summand of one coset uses the same part of the distinguished
test. Other test factors can be absorbed in an arbitrary coefficient. -/
theorem coset_part (he : x.G.kind = .evenO) (a : A s.Index) (f : B.S.Test (B.P x).group)
    (wgt : s.family.Full → ℂ) :
    Late.cosetValue s x.G.kind (fun y => gl y f * wgt y) (s.family.centralRelations.mkQ a) =
      Late.cosetValue s x.G.kind
        (fun y => gl y (B.partTest x (s.family.det a) f) * wgt y)
        (s.family.centralRelations.mkQ a) := by
  rw [he]
  dsimp only [Late.cosetValue]
  refine congrArg (HMul.hMul (Late.Slice.scalar (s := s) (k := .evenO))) ?_
  apply Finset.sum_congr rfl
  rintro ⟨_,b,hb,rfl⟩ _
  dsimp only
  rw [← map_add]
  have h := gl_part M C Z hk lower gl ev he (a + b) f
  rw [map_add (s.family.det), show s.family.det b = 0 from hb, add_zero] at h
  rw [h]

end Transfers.DiscreteSamples
end Langlands.Endoscopy.Classification.PacketTable
