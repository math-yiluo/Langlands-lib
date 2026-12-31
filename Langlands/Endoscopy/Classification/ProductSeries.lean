import Langlands.Endoscopy.Classification.ProjectedProducts

/-! # The connected product comparison from a series of discrete copies -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.DiscreteSamples.ProductData
open GlobalPacket Packet Provisional
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
universe u v w i g r o a b c d e j h l t p n

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {X : B.Transfers.{u,v,w,i,g,r,o,a}} {C : X.DiscreteSamples.{u,v,w,i,g,r,o,a,b,c,d} x}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,e} x} {T : D.Places}
    (P : C.ProductData.{u,v,w,i,g,r,o,a,b,c,d,e,j,h,l,t,p} T)
    (f : B.S.Test (B.P x).group) (t : P.U.Tests) (w : T.Tests)

/-- The product at an unshifted endoscopic element, without the global sign. -/
def transferTerm (y : Late.components D.blocks x.G.kind) : ℂ :=
  P.gl y.val f * P.U.value (P.assembly.matchAt.localization.full
    ((Late.arthur D.blocks x.G.kind).val + y.val)) t *
    ∏ v, (T.aux v).packetFactor (P.lift y.val) (w v)

theorem shift (scale : ℂ) :
    letI := Fintype.ofFinite (Late.components D.blocks x.G.kind)
    Late.Slice.scalar (s := D.blocks) (k := x.G.kind) *
      ∑ y : Late.components D.blocks x.G.kind, P.signs.epsilon y.val *
        (scale * P.transferTerm f t w (Late.arthur D.blocks x.G.kind + y)) =
      scale * Late.cosetValue D.blocks x.G.kind (fun y => P.gl y f * P.coefficient t w y) 0 := by
  let _ := Fintype.ofFinite (Late.components D.blocks x.G.kind)
  let z := Late.arthur D.blocks x.G.kind
  have h2 : z.val + z.val = 0 := by
    rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from CharTwo.two_eq_zero, zero_smul]
  dsimp only [Late.cosetValue]
  rw [mul_left_comm scale]
  refine congrArg (HMul.hMul (Late.Slice.scalar (s := D.blocks) (k := x.G.kind))) ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft z) _ _ fun y => ?_
  have hz : D.blocks.family.centralRelations.mkQ (Late.arthurVector D.blocks) = z.val := rfl
  simp only [zero_add, coefficient, transferTerm, Equiv.coe_addLeft, Submodule.coe_add, hz,
    show Late.arthur D.blocks x.G.kind = z from rfl, ← add_assoc, h2]
  ring

/-- One row before multiplicities. -/
def traceTerm (k : P.J) : ℂ :=
  B.S.theta (B.P x).group (P.rows.localLabel k) f * P.U.trace (P.rows.aux k) t *
    T.rowTrace (P.A k) w

/-- Each occurrence belongs to one isotypic part. Several rows may have
that parent, and some parts may have no visible row. -/
structure FibreRows {I : Type n} (mult : I → ℕ) where
  parent : P.J → I
  copies : P.J → ℕ
  weight : ∀ k, P.rows.weight k = mult (parent k) * copies k

namespace FibreRows
variable {P} {I : Type n} {mult : I → ℕ} (R : P.FibreRows mult)

/-- Character expansion of an individual copy in the specified tests. -/
def Expands (scale : ℂ) (χ : I → ℂ) : Prop :=
  ∀ i, χ i = scale * componentFactor D.blocks x.G.kind *
    ∑ k, if i = R.parent k then (R.copies k : ℂ) * P.traceTerm f t w k else 0

variable {f t w} {scale : ℂ} {χ : I → ℂ}

theorem hasSum (h : R.Expands f t w scale χ) :
    HasSum (fun i => (mult i : ℂ) * χ i)
      (scale * componentFactor D.blocks x.G.kind * P.spectral t w f) := by
  let a := scale * componentFactor D.blocks x.G.kind
  let val := fun k => a * ((P.rows.weight k : ℂ) * P.traceTerm f t w k)
  have hs : HasSum (fun i => ∑ k, if i = R.parent k then val k else 0) (∑ k, val k) :=
    hasSum_sum (s := Finset.univ) (fun k _ => hasSum_ite_eq (R.parent k) (val k))
  have he : ∑ k, val k = a * P.spectral t w f := by
    unfold spectral
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [val, traceTerm]
    ring
  rw [he] at hs
  apply hs.congr_fun
  intro i
  rw [h i, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hi : i = R.parent k
  · subst i
    simp only [ite_true, val, a, R.weight, Nat.cast_mul]
    ring
  · simp only [hi, ite_false, mul_zero]

/-- Match the series at one adelic test, allowing the same nonzero
normalization on the transfer and the discrete characters. -/
theorem connected (h : R.Expands f t w scale χ) (hs : scale ≠ 0)
    (stable : letI := Fintype.ofFinite (Late.components D.blocks x.G.kind)
              HasSum (fun i => (mult i : ℂ) * χ i)
                (Late.Slice.scalar (s := D.blocks) (k := x.G.kind) *
                  ∑ y : Late.components D.blocks x.G.kind, P.signs.epsilon y.val *
                    (scale * P.transferTerm f t w (Late.arthur D.blocks x.G.kind + y)))) :
    Late.cosetValue D.blocks x.G.kind (fun y => P.gl y f * P.coefficient t w y) 0 =
      componentFactor D.blocks x.G.kind * P.spectral t w f := by
  have hv := stable.unique (R.hasSum h)
  rw [P.shift, mul_assoc scale, mul_right_inj' hs] at hv
  exact hv

end FibreRows
end Langlands.Endoscopy.Classification.PacketTable.Transfers.DiscreteSamples.ProductData
