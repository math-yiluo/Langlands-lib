import Langlands.Endoscopy.Classification.ResidualInductionProof
import Langlands.Endoscopy.Classification.IdentityUnitaryProof
import Langlands.Endoscopy.Classification.InducedUnitarityProof

/-! # Unitarity by residual comparison at the Arthur element -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.ProperInduction
open Packet Packet.BlockProjection ECR.Parabolic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2100000
universe u v w i g r o a l
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (p : B.ProperInduction x)
    (D : B.Transfers.{u,v,w,i,g,r,o,a})
    {T : GeneralLinearData.{u,v,w,l} B.C p.glBlocks} {I : p.MatrixOfClasses}
    (J : Induction T B.S (B.P p.residual) (B.P x) I)

/-- Only the embedded residual Arthur representative and tests supported on
the identity component. The auxiliary factor comparisons may depend on the test. -/
def OriginTests : Prop :=
  let z := (B.P p.residual).sArthur
  let small := D.E p.residual z
  let large := D.E x (pad p.keep z)
  ∀ f : (B.group x).IdentityTest,
    ∃ (F : Factors.{u,v,w,i,g,max g (r+1),o,a,g,l} T small large)
      (n : ℕ) (h : Fin n → large.Tests) (k : Fin n → small.Tests)
      (f₀ : B.S.Test (B.P p.residual).group),
      MatchesSum large f.val h ∧ f₀.val = J.contract f.val ∧ MatchesSum small f₀ k ∧
      (∀ j, F.Linked (h j) (k j)) ∧
      (n ≠ 1 → TensorRelation (B.packet x) large n ∧
        TensorRelation (B.packet p.residual) small n)

variable {p D J}

private theorem padded_support (p : B.ProperInduction x) (f : (B.group x).IdentityTest) :
    B.S.Support (B.P x) (pad p.keep (B.P p.residual).sArthur) f.val := by
  have h : pad p.keep (B.P p.residual).sArthur ∈ (B.P x).family.plus := by
    rw [GoodFamily.plus, LinearMap.mem_ker, p.alignment.det, ECR.Parameter.det_sArthur]
  exact fun _ => ⟨fun _ => f.property, fun hn => (hn h).elim⟩

theorem TransferTests.origin (ht : p.TransferTests D J) : p.OriginTests D J := by
  obtain ⟨F,hF⟩ := ht (B.P p.residual).sArthur
  exact fun f => ⟨F,hF f.val (padded_support p f)⟩

private theorem residual_support {f : (B.group x).IdentityTest}
    {f₀ : B.S.Test (B.P p.residual).group} (hc : f₀.val = J.contract f.val) :
    B.S.Support (B.P p.residual) (B.P p.residual).sArthur f₀ := by
  have hs : (B.P p.residual).sArthur ∈ (B.P p.residual).family.plus :=
    (B.P p.residual).det_sArthur
  refine fun _ => ⟨fun _ z hz => ?_,fun hn => (hn hs).elim⟩
  rw [hc, ECR.Parabolic.Induction.contract, Expansion.average]
  exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _
    (J.component f.val j z fun y hy => f.property y (mt hy.mp hz)))

/-- The two matched sums compare the unsigned trace with the unmarked
induction matrix. Padding takes the Arthur element to its class in the quotient. -/
theorem OriginTests.unsigned (ht : p.OriginTests D J)
    (hQ : ECR.ECR2Statement (B.packet x) (D.E x (pad p.keep (B.P p.residual).sArthur)))
    (hP : ECR.ECR2Statement (B.packet p.residual) (D.E p.residual (B.P p.residual).sArthur)) (f : (B.group x).IdentityTest) :
    ((B.C.kind (B.P x).group).index : ℂ) * B.arthurTrace x f =
      ∑ j, B.S.realize (B.P x).group (I ((B.packet p.residual).label j)) f.val := by
  let z := (B.P p.residual).sArthur
  obtain ⟨F,n,h,k,f₀,hh,hc,hk,link,extn⟩ := ht f
  have hboth : TensorRelation (B.packet x) (D.E x (pad p.keep z)) n ∧
      TensorRelation (B.packet p.residual) (D.E p.residual z) n := by
    by_cases hn : n = 1
    · subst n
      simp only [TensorRelation, ite_true]
      exact ⟨hQ, hP⟩
    exact extn hn
  have he : B.arthurTrace x f = B.S.distribution (B.P p.residual) (B.packet p.residual) z f₀ := by
    have hpad : B.S.distribution (B.P x) (B.packet x) (pad p.keep z) f.val = B.arthurTrace x f := by
      simp only [arthurTrace, ECR.Spectrum.distribution, z, map_add, p.shift]
    rw [← hpad, ← hboth.1.apply (padded_support p f) hh,
      ← hboth.2.apply (residual_support (J := J) (f := f) hc) hk]
    exact Finset.sum_congr rfl fun j _ => F.value_eq (link j)
  rw [he]
  simpa only [zero_add, map_zero, ECR.Spectrum.weightedValue, AddChar.map_zero_eq_one, one_mul]
    using (J.weighted_contract (B.packet p.residual) hc 0).symm

variable {L : B.GeneralLinear} {P : ParabolicModel (B.group x).X (p.Levi L)}

/-- The inducing forms pass to the irreducible summands. No matching of
those summands with individual target occurrences is used. -/
theorem Unmarked.realize_mem (U : p.Unmarked L P I)
    (hu : ∀ c : p.Class, IsUnitarizable (p.ind L P c)) (c : p.Class) :
    (fun f : (B.group x).IdentityTest => B.S.realize (B.P x).group (I c.val) f.val) ∈
      (B.group x).UnitarySpan.{g,r} := by
  let θ (j : U.summand c.val) := fun f : (B.group x).IdentityTest =>
    (B.group x).theta (U.label c.val j) f.val
  have mem (j) : θ j ∈ (B.group x).UnitarySpan.{g,r} := by
    have hj := (hu c).of_injective ((U.splitting c).inc j)
      (Function.LeftInverse.injective (g := (U.splitting c).proj j) ((U.splitting c).retract j))
    exact Submodule.subset_span ⟨_, (U.label c.val j).property,
      (U.label c.val j).val.exists_eq.choose_spec.1, hj, rfl⟩
  have he : (fun f : (B.group x).IdentityTest => B.S.realize (B.P x).group (I c.val) f.val) =
      ∑ j, θ j := by
    funext f
    simp only [U.matrix c, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ =>
      (B.S.realize_single (U.label c.val j) 1 f.val).trans (one_mul _)
  rw [he]
  exact Submodule.sum_mem _ fun j _ => mem j

theorem OriginTests.unitary (ht : p.OriginTests D J)
    (hQ : ECR.ECR2Statement (B.packet x) (D.E x (pad p.keep (B.P p.residual).sArthur)))
    (hP : ECR.ECR2Statement (B.packet p.residual) (D.E p.residual (B.P p.residual).sArthur))
    (U : p.Unmarked L P I) (hu : ∀ c : p.Class, IsUnitarizable (p.ind L P c)) :
    B.UnitaryMembers x := by
  have pos : 0 < x.G.degree := Nat.zero_le _ |>.trans_lt p.smaller
  apply (B.arthurTrace_mem_iff x pos).mp
  have hi : ((B.C.kind (B.P x).group).index : ℂ) ≠ 0 := by
    cases B.C.kind (B.P x).group <;> norm_num [ECR.Kind.index]
  apply (Submodule.smul_mem_iff _ hi).mp
  have he : ((B.C.kind (B.P x).group).index : ℂ) • B.arthurTrace x =
      ∑ j, fun f : (B.group x).IdentityTest =>
        B.S.realize (B.P x).group (I ((B.packet p.residual).label j)) f.val := by
    funext f
    rw [Finset.sum_apply]
    exact ht.unsigned hQ hP f
  rw [he]
  exact Submodule.sum_mem _ fun j _ => U.realize_mem hu ((B.packet p.residual).toSupport j)

end Langlands.Endoscopy.Classification.PacketTable.ProperInduction
