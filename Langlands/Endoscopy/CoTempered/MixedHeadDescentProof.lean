import Langlands.Endoscopy.CoTempered.MixedHeadDescent
import Langlands.Endoscopy.ECR.ParabolicDescentProof

/-! # The supported comparison by descent and tempered transfer -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR Parabolic
open scoped Classical
universe u v w i g r o a b l
namespace MixedHead
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {x y z : Key K} {F : Family B x y} {A₀ : Multiset B.C.Block}
    {T : GeneralLinearData.{u,v,w,l} B.C A₀}
    {J : Induction T B.S (B.P x) (B.P y) F.character}
    {same : (B.P z).group = (B.P y).group}
    {v : A (B.P x).I} {s : A (B.P y).I} {c : A (B.P z).I}
    {n : Bool} {t : B.S.Test (B.P y).group}

private theorem product_eq (h : (D.E x v).Tests) (n : Bool) :
    (D.E x v).value h = stable D x v h n * stable D x v h (!n) := by
  have side {M : Multiset B.C.Block} (d : B.Side x M) (f : B.S.ConnectedTest d.factor.param.group) :
      B.S.connectedValue d.factor.param (d.eq ▸ B.packet d.key) f =
        B.S.connectedValue _ (B.packet d.key) (d.atKey rfl f) :=
    (B.S.connectedValue_heq d.eq (eqRec_heq _ _).symm (eqRec_heq _ _)).symm
  have he := congrArg₂ (· * ·) (side (D.choice x v).pos h.1) (side (D.choice x v).neg h.2)
  cases n with
  | false => exact he
  | true => exact he.trans (mul_comm _ _)

private theorem stable_cast {a b : Key K} (e : a = b) (h : B.S.ConnectedTest (B.P a).group) :
    B.S.connectedValue _ (B.packet a) h = B.S.connectedValue _ (B.packet b) (e ▸ h) := by
  subst b
  rfl

namespace DescentPiece
variable (R : DescentPiece D J same v s c n t)

/-- The contracted ordinary test and the principal contraction give the
same distribution by ECR2 at the remainder and ECR1 on its two factors. -/
private theorem base_eq (hx : D.ECR2 x) (hx₁ : D.ECR1 (keyAt D x v n))
    (ho : D.ECR1 (keyAt D y s (!n))) :
    B.S.distribution (B.P x) (B.packet x) v R.base = R.P.R.trace R.P.f * stable D y s R.h (!n) := by
  have linear : B.S.distribution (B.P x) (B.packet x) v R.base =
      ∑ j, R.coeff j * B.S.distribution (B.P x) (B.packet x) v (R.tests j) := by
    unfold Spectrum.distribution
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have he : (B.group x).theta ((B.packet x).label j) R.base =
        ∑ i, R.coeff i * (B.group x).theta ((B.packet x).label j) (R.tests i) :=
      J.linear R.len R.coeff R.tests R.base R.expand _
    rw [he]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [linear, R.trace, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  have hu : stable D x v (R.pairs j) (!n) = stable D y s R.h (!n) :=
    (stable_cast R.common _).trans ((ho _ _ (R.matchesOther j)).symm.trans (ho _ _ R.P.first))
  have hg : (D.L (keyAt D x v n)).extendedTheta (R.gl j) = stable D x v (R.pairs j) n :=
    hx₁ _ _ (R.matchesGL j)
  rw [← hx _ _ (R.support j) _ (R.matchesBase j), product_eq _ n, hu, hg, mul_assoc]

private theorem mix_eq (h : MixedHeadTransferStatement.{u,v,w,i,g,r,o,a})
    (k : MixedKernelStatement.{g,r,r}) (ht : (B.P x).sArthur = 0) (hx : D.ECR2 x)
    (hx₁ : D.ECR1 (keyAt D x v n)) (hy₁ : D.ECR1 (keyAt D y s n))
    (hz₁ : D.ECR1 (keyAt D z c n)) (ho : D.ECR1 (keyAt D y s (!n))) :
    B.S.weightedValue (B.packet x) F.character ((B.P x).family.centralRelations.mkQ v) t =
      ((B.C.kind (B.P y).group).index : ℂ) * ((D.E y s).value R.h + (D.E z c).value R.k) := by
  rw [J.weighted_contract (B.packet x) R.contract, ht, add_zero, R.base_eq hx hx₁ ho,
    h k D y s z c n R.h R.k R.P hy₁ hz₁ ho]

private theorem support_diag (hs : B.S.Support (B.P y) s t)
    (hd : (B.P z).family.det c = (B.P y).family.det s)
    (e : (B.P z).group = (B.P y).group) :
    B.S.Support (B.P z) c (cast (congrArg B.S.Test e.symm) t) := by
  let aux (G : B.C.G) (d : ZMod 2) (f : B.S.Test G) := B.C.kind G = .evenO →
    (d = 0 → ∀ a, ¬ B.S.inIdentity G a → f.val a = 0) ∧
    (d ≠ 0 → ∀ a, B.S.inIdentity G a → f.val a = 0)
  change aux _ ((B.P z).family.det c) _
  rw [hd]
  have tr {G H : B.C.G} (e : G = H) (d : ZMod 2) (f : B.S.Test H) :
      aux H d f → aux G d (cast (congrArg B.S.Test e.symm) f) := by subst G; exact id
  exact tr e _ _ hs

private theorem diag_eq (ht : (B.P z).sArthur = 0) (hz : D.ECR2 z)
    (hs : B.S.Support (B.P y) s t) (hd : (B.P z).family.det c = (B.P y).family.det s) :
    B.S.weightedValue (B.packet z) (diagonal y z same) ((B.P z).family.centralRelations.mkQ c) t =
      ((B.C.kind (B.P y).group).index : ℂ) * (D.E z c).value R.k := by
  have h := B.S.distribution_shift (B.packet z) c (cast (congrArg B.S.Test same.symm) t)
  rw [ht, add_zero, ← hz c _ (support_diag hs hd same) R.k R.diag] at h
  refine Eq.trans ?_ ((congrArg (fun G => ((B.C.kind G).index : ℂ) * (D.E z c).value R.k)
    same.symm).trans h).symm
  unfold Spectrum.weightedValue diagonal
  refine Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
  rw [B.S.realize_single, one_mul]
  exact B.S.theta_heq same.symm (cast_heq (congrArg B.S.Irr same) _) (cast_heq _ _).symm
end DescentPiece

private theorem weight_sum {I H : Type*} [AddCommGroup H] (Q : PairedPacket I H)
    (V : I → B.S.Irr (B.P y).group →₀ ℂ) (a : H) {m : ℕ} (u : Fin m → B.S.Test (B.P y).group)
    (h : ∀ π, B.S.theta _ π t = ∑ j, B.S.theta _ π (u j)) :
    B.S.weightedValue Q V a t = ∑ j, B.S.weightedValue Q V a (u j) := by
  simp only [Spectrum.weightedValue_eq, Spectrum.realize, Finsupp.linearCombination_apply,
    Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.smul_sum]
  exact congrArg (_ • ·) (h j)
end MixedHead

open MixedHead in
theorem mixedHeadDescent : MixedHeadDescentStatement.{u,v,w,i,g,r,o,a,b,l} := by
  intro ht hk W _ _ K B D x y z F A₀ T J same Z M b U hu px tx pz tz hx hz hrel hdesc he he'
  refine ⟨⟨same, U.P.erase, U.correct, U.generator, hu.at_zero, he, he', hu.det, hu.detDiag, ?_⟩,
    rfl, rfl, rfl⟩
  intro s f hf
  obtain ⟨m, t, hsum, hs, hp⟩ := hdesc s f hf
  let R := fun j => Classical.choice (hp j)
  refine ⟨m, t, fun j => (R j).h, hsum, fun j =>
    ⟨(B.S.support_shift _ _ _).mpr (hs j), (R j).mix⟩, ?_⟩
  obtain ⟨rx, ry, rz, ro⟩ := hrel s
  rw [weight_sum _ _ _ t hsum, weight_sum _ (diagonal y z same) _ t hsum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(R j).mix_eq ht hk (PacketTable.sArthur_eq_zero px tx) hx rx ry rz ro,
    (R j).diag_eq (PacketTable.sArthur_eq_zero pz tz) hz
      ((B.S.support_shift _ _ _).mpr (hs j)) (by rw [map_add, Parameter.det_sArthur, add_zero, hu.detDiag]),
    mul_add,
    add_sub_cancel_right]

end Langlands.Endoscopy.CoTempered
