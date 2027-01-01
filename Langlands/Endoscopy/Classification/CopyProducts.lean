import Langlands.Endoscopy.Classification.ReflectedCopies
import Langlands.Endoscopy.Classification.ExtensionProducts

/-! # Product data from a family of connected tuples -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.SimpleLifts
open GlobalPacket Packet Provisional
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u v w i g r o h l t p n a b c d m

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places}
    {X : B.Transfers.{u,v,w,i,g,r,o,a}}

/-- Supplementary packets, global signs and a finite family of connected
copies, before extending the labels or comparing distributions. -/
structure CopyProducts (A : Assembly T) where
  factors : PairFactors D.blocks
  signs : factors.Signs
  free : ∀ v, (T.aux v).packet.MultiplicityFree
  onto : ∀ v, Function.Surjective (T.aux v).packet.pairing
  U : AuxiliaryFamily.{h,l,t,p,i} (B.P x).family.Full
  H : CopyFamily.{u,v,w,i,g,r,o,n,max h l} A U.Tuple
  reflection : x.G.kind = .evenO → (∀ k : D.blocks.Index, Even k.val.degree) →
    ∃ (v : T.V) (F : ((T.aux v).table.group (T.aux v).key).Reflection),
      Nonempty (H.Flip v F) ∧ T.EvenFactors v ∧ (T.aux v).table.EvenAction (T.aux v).key ∧
      Function.Injective (T.aux v).packet.pairing

namespace CopyProducts
variable {A : Assembly T} (P : CopyProducts.{u,v,w,i,g,r,o,h,l,t,p,n} A)
    (R : JointExtensions T) (C : X.DiscreteSamples.{u,v,w,i,g,r,o,a,b,c,d} x)

/-- Take the local GL trace on a presentation supplied by the ordered cuts.
The component section is chosen independently of all tests. -/
def product : C.ProductData T where
  assembly := A
  factors := P.factors
  signs := P.signs
  free := P.free
  onto := P.onto
  U := P.U
  J := P.H.Index R
  A := P.H.labels R
  rows := P.H.rows R
  reflection := by
    intro he hd
    obtain ⟨v,F,⟨Q⟩,hv,ha,hi⟩ := P.reflection he hd
    exact ⟨v,F,⟨Q.outerRows R⟩,hv,ha,hi⟩
  lift y := (D.blocks.family.centralRelations.mkQ_surjective y).choose
  section_eq y := (D.blocks.family.centralRelations.mkQ_surjective y).choose_spec
  gl y f := (↑(B.C.kind (B.P x).group).index : ℂ) *
    (C.exists_sum (Transfers.representative B x (A.matchAt.localization.full y)) f).some.trace
  evaluates y f := ⟨(C.exists_sum _ _).some,rfl⟩

/-- Over each fixed copy and supplementary tuple, all distinguished
extensions with equivalent restriction are present once. -/
def extensions : (P.product R C).ExtensionRows where
  fibre := P.H.fibre R
  weight _ _ h := congrArg P.H.weight (congrArg Prod.fst h)
  aux _ _ h := congrArg P.H.aux (congrArg Prod.fst h)
  labels _ _ h := congrArg Prod.snd h
  unique _ _ h he := P.H.ext R (congrArg Prod.fst h) he (congrArg Prod.snd h)
  complete k _ _ _ ρ e := P.H.complete R k ρ e.some

theorem projected (he : x.G.kind = .evenO) (even : ∀ j : D.blocks.Index, Even j.val.degree)
    (h : (P.product R C).Connected) : (P.product R C).Projected :=
  (P.extensions R C).projected h he R.main.regular even

variable {I : Type m} (mult : I → ℕ)

/-- The labels of one tuple share a parent and a factor in the weight.
Multiple tuples can come from the same parent. -/
structure Parts where
  parent : P.H.I → I
  copies : P.H.I → ℕ
  weight : ∀ j, P.H.weight j = mult (parent j) * copies j

namespace Parts
variable {P mult} (S : P.Parts mult)

def fibreRows : (P.product R C).FibreRows mult where
  parent k := S.parent k.1
  copies k := S.copies k.1
  weight k := S.weight k.1

end Parts

variable (f : B.S.Test (B.P x).group) (t₀ : P.U.Tests) (w₀ : T.Tests)

def value (j : P.H.I) : ℂ := P.U.trace (P.H.aux j) t₀ *
  ∏ v, (A.globalization.jointGroup v).onIdentity.theta (P.H.factors j v)
    ((A.globalization.jointGroup v).inside (R.average A f w₀ v))

theorem sum (j : P.H.I) (ha : A.Above (P.H.factors j)) :
    ∑ k : R.Row (P.H.factors j), (P.product R C).traceTerm f t₀ w₀ ⟨j,k⟩ =
      2 ^ Fintype.card (Option T.V) * P.value R f t₀ w₀ j := by
  unfold value
  rw [← mul_left_comm, ← R.sum ha, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_right_comm _ _ _ |>.trans (mul_comm _ _)

namespace Parts
variable {P mult} (S : P.Parts mult)

/-- Compute the full expansion of each individual character from its
connected tuple terms. Each occurrence contributes to one parent only. -/
theorem expands (f : B.S.Test (B.P x).group) (t₀ : P.U.Tests) (w₀ : T.Tests)
    (scale : ℂ) (χ : I → ℂ) (ha : ∀ j, A.Above (P.H.factors j))
    (hχ : ∀ i, χ i = scale * componentFactor D.blocks x.G.kind *
      2 ^ Fintype.card (Option T.V) * ∑ j, if i = S.parent j then
        (S.copies j : ℂ) * P.value R f t₀ w₀ j else 0) :
    (S.fibreRows R C).Expands f t₀ w₀ scale χ := by
  intro i
  rw [hχ, mul_assoc, Finset.mul_sum]
  apply congrArg (scale * componentFactor D.blocks x.G.kind * ·)
  change _ = ∑ k : P.H.Index R, if i = S.parent k.1 then
    (S.copies k.1 : ℂ) * (P.product R C).traceTerm f t₀ w₀ k else 0
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : i = S.parent j
  · simp only [hj, ite_true, ← Finset.mul_sum, P.sum R C f t₀ w₀ j (ha j)]
    exact mul_left_comm _ _ _
  · simp only [hj, ite_false, Finset.sum_const_zero, mul_zero]

end Parts
end CopyProducts
end Langlands.Endoscopy.Classification.PacketTable.SimpleLifts
