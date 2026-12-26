import Langlands.Endoscopy.CoTempered.MixedComponentPositive
import Langlands.Endoscopy.CoTempered.JacquetCriterionProof

/-! # The marked family of positive inductions -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet ECR MixedReplacement MixedEndpoint
open MixedTableScope MixedProjection MixedTop MixedComponentTop
open scoped Classical
universe u g r i o w t v k a l h₀
namespace MixedComponentPositive

private def half {U : Type*} (F : Module.End ℕ (U →₀ ℕ)) : Module.End ℕ (U →₀ ℕ) :=
  Finsupp.linearCombination ℕ fun x => (F (atom x)).mapRange (fun n => n / 2) rfl

private theorem twice {U : Type*} (F : Module.End ℕ (U →₀ ℕ))
    (h : ∀ x y, 2 ∣ F (atom x) y) (z : U →₀ ℕ) : F z = 2 • half F z := by
  have col (x : U) : F (atom x) = 2 • half F (atom x) := by
    rw [half,atom,Finsupp.linearCombination_single,one_smul]
    ext y
    rw [Finsupp.smul_apply,Finsupp.mapRange_apply,smul_eq_mul]
    exact (Nat.mul_div_cancel' (h x y)).symm
  rw [← Finsupp.sum_single z,Finsupp.sum,map_sum,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finsupp.smul_single_one,map_smul,map_smul]
  change z x • F (atom x) = 2 • z x • half F (atom x)
  rw [col,smul_comm]

private theorem bottom (replacement : MixedReplacementStatement.{w})
    {W : Type w} [DecidableEq W] {X : StarCaseData.{u,g,r,i,o,w} W}
    {C : StarChain X.φ₀ X.p₀} {dual : W → W} {hρ : dual C.ρ = C.ρ}
    {hg : dual X.block = X.block} (hc : C.CaseC) (self : ∀ z ∈ X.φ₀, dual z.1 = z.1)
    (pos : ∀ z ∈ X.φ₀, 0 < z.2) (ht : C.t = C.d) (φ : Multiset (W × ℕ))
    (hp : φ = natBlocks (MixedShift.replacement X C dual hρ hg).blocks.base) :
    (C.ρ,C.d) ∉ φ ∧ (C.d = 2 ∨ (C.ρ,C.d-2) ∈ φ) := by
  have hm := hc.2.2.1
  have hd := C.hd
  have mult : X.φ₀.count (C.ρ,C.d) = C.m := rfl
  have bal : φ + (Multiset.replicate (C.m-2+1) (C.ρ,C.d) + {(C.ρ,C.t)}) =
      X.φ₀ + JacquetBlocks.added C.ρ C.d (C.m-2) := by
    rw [hp]
    exact (replacement (MixedShift.replacement X C dual hρ hg) (fun _ => 1) (fun _ _ => True)
      (fun z hz => ⟨pos z hz,self z hz,trivial⟩) hd C.dt C.parity.symm
      (show X.φ₀.count (C.ρ,C.d) = C.m - 2 + 2 by omega)
      (C.mem C.t C.dt le_rfl C.parity) one_pos).2.1
  rw [ht] at bal
  have ne : C.d - 2 ≠ C.d := by omega
  constructor
  · have eq := congrArg (Multiset.count (C.ρ,C.d)) bal
    simp only [Multiset.count_add,Multiset.count_replicate_self,Multiset.count_singleton_self] at eq
    have lo : (JacquetBlocks.added C.ρ C.d (C.m-2)).count (C.ρ,C.d) = 0 := by
      unfold JacquetBlocks.added
      split <;> simp [Multiset.count_replicate,ne]
    rw [← Multiset.count_eq_zero]
    omega
  · rcases hc.1 with eq | mem
    · exact Or.inl eq
    right
    have h : (C.ρ,C.d-2) ∈ φ + (Multiset.replicate (C.m-2+1) (C.ρ,C.d) + {(C.ρ,C.d)}) := by
      rw [bal]
      exact Multiset.subset_add_left mem
    exact (Multiset.mem_add.mp h).resolve_right (by simp [Multiset.mem_replicate,ne])

private theorem retained {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {G : Index (Quadratic V)} {x : Key K}
    (hx : Within G x.G) (π : B.S.Irr (B.P x).group) : keep (B := B) G ⟨(B.P x).group,π⟩ := by
  change Within G (B.index (B.P x).group)
  rwa [B.group_eq]

end MixedComponentPositive
open MixedComponentPositive

set_option maxHeartbeats 4200000 in
theorem mixedComponentPositive : MixedComponentPositiveStatement.{u,g,r,i,o,w,t,v,k,a,l,h₀} := by
  intro replacement endpoint V grp top K B J Λ S R W dec ok c C dual hρ hg x y z p N q H h L
    A d I sel G ext hc self mem laws sep prev outside reads agree Z
  let test : TableIrr B → Prop := keep G
  have kept (j) : test (I.E.occ j).code := retained (B := B) (x := h.residual) Z.innerGroup _
  have belongs (j) : I.base.scope.mem (I.E.occ j) := (mem _).mpr (kept j)
  refine ⟨{
    G := fun e => cut test (Z.full e)
    Q := fun e => half (I.T.jac C.ρ e ^ 2)
    inner := ?_
    outer := ?_
    standard := reads.factors ext A.V I.L agree
    param := ?_
    pair := ?_
    divided := fun e he ht hu hp => twice _ (Z.even e he ht hu hp)
    commute := ?_
    endpoint := ?_ }⟩
  · intro u j
    rw [(laws C.d).inside _ _ (retained (B := B) (x := h.residual) Z.innerGroup u.val)]
    exact Z.inner u j
  · intro u j
    rw [(laws C.d).inside _ _ (retained (B := B) (x := q.residual) Z.outerGroup u.val)]
    exact Z.outer u j
  · intro e he hu hp j π hπ
    rw [(laws e).inside _ _ (kept j)] at hπ
    obtain ⟨τ,hτ,param,_⟩ := Z.branching e he hu hp ⟨I.E.occ j,belongs j⟩ (Z.bound e he hu hp j) π.code hπ
    have eq : τ.val = π := I.T.code hτ
    subst π
    exact param
  · intro e he ht hu hp
    obtain ⟨U,V',rule⟩ := Z.pair e he ht hu hp
    exact ⟨_,_,(laws e).pair _ _ _ _ rule⟩
  · intro e he ht hp
    rw [Z.positive]
    exact (laws e).commutes _ (Z.commute e he ht hp)
  · intro ht j
    obtain ⟨M⟩ := Z.split ht j (belongs j)
    have eq : (I.E.occ j).param I.T.L = natBlocks (MixedShift.replacement c.X C dual hρ hg).blocks.base := sel.param
    obtain ⟨ha,hl⟩ := bottom replacement hc self (fun _ h => c.blocks.length_pos h) ht _ eq
    have crit : I.T.system.Criterion :=
      jacquetCriterion I.T.spectrum (fun σ b e _ _ => TableOcc.gen_sq I.T.L σ b e) I.T.top
    obtain ⟨v,_,⟨row⟩⟩ := endpoint I.T I.base.scope C.ρ C.d Z.Y _ _ C.hd ha hl (outside _) crit prev
      I.tempered sep M
    have pure : Pure test (Z.Y.A (atom (I.E.occ j).code)) := by
      intro u hu
      obtain ⟨τ,hτ,_⟩ := Z.Y.source ⟨I.E.occ j,belongs j⟩ M.bound u hu
      exact hτ ▸ (mem τ.val).mp τ.property
    rw [Z.positive,Z.bottom]
    exact ⟨_,_,_,_,(laws C.d).endpoint _ _ _ _ _ _ _ _ (kept j) pure row⟩

end Langlands.Endoscopy.CoTempered
