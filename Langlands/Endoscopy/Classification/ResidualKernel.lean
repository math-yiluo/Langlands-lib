import Langlands.Endoscopy.Classification.ResidualPrincipalDescent

/-! # Detecting the ordered character by simultaneous regular rows -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.OrderedCuts
open HarmonicAnalysis Packet CoTempered CoTempered.OrderedResidual
open scoped Classical
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {s : A (B.P x).I} (Y : D.OrderedCuts x s)

abbrev posRow (δ : Y.groupOrbits.Regular) :=
  (B.group (D.choice x s).pos.key).orbital (Y.groupOrbits.pos δ)

abbrev negRow (δ : Y.groupOrbits.Regular) :=
  (B.group (D.choice x s).neg.key).orbital (Y.groupOrbits.neg δ)

/-- Principal zero matches on the positive projection and on the negative
fibres over positive orbital distributions up to a nonzero scalar. -/
structure KernelRows : Prop where
  pos : ∀ t : B.S.ConnectedTest (B.P (D.choice x s).pos.key).group,
    (∀ δ, Y.posRow δ t.val = 0) →
    (D.L (D.choice x s).pos.key).matching (D.L (D.choice x s).pos.key).principal
      (0 : SchwartzBruhat (D.gl (D.choice x s).pos.key).glGroup.X) t
  neg : ∀ δ, ∀ t : B.S.ConnectedTest (B.P (D.choice x s).neg.key).group,
    (∀ ε, (∃ c : ℂˣ, Y.posRow ε = (c : ℂ) • Y.posRow δ) → Y.negRow ε t.val = 0) →
    (D.L (D.choice x s).neg.key).matching (D.L (D.choice x s).neg.key).principal
      (0 : SchwartzBruhat (D.gl (D.choice x s).neg.key).glGroup.X) t

namespace KernelRows
variable {Y}

private abbrev stable (B : PacketTable.{u,v,w,i,g,r,o} K) (y : Key K) :
    Distribution (B.group y).X := Generic.tableStable B (B.P y) (B.packet y)

private theorem stable_eq (y : Key K) (f : B.S.ConnectedTest (B.P y).group) :
    stable B y f.val = B.S.connectedValue (B.P y) (B.packet y) f := by
  simp only [stable, Generic.tableStable, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  rfl

private theorem stable_zero {y : Key K} (h : D.ECR1 y) (t : B.S.ConnectedTest (B.P y).group)
    (ht : (D.L y).matching (D.L y).principal (0 : SchwartzBruhat (D.gl y).glGroup.X) t) :
    stable B y t.val = 0 := by
  rw [stable_eq, ← h _ _ ht]
  exact map_zero (D.gl y).character

private theorem stable_side {M : Multiset B.C.Block} (T : B.Side x M)
    (t : B.S.ConnectedTest T.factor.param.group) :
    stable B T.key (T.atKey rfl t).val =
      B.S.connectedValue T.factor.param (T.eq ▸ B.packet T.key) t := by
  rw [stable_eq]
  have aux {P : ECR.Parameter.{u,v,w,i} B.C} (e : B.P T.key = P)
      (f : B.S.ConnectedTest P.group) :
      B.S.connectedValue (B.P T.key) (B.packet T.key)
        ((congrArg ECR.Parameter.group e.symm) ▸ f) =
      B.S.connectedValue P (e ▸ B.packet T.key) f := by
    subst P
    rfl
  exact aux T.eq t

private abbrev ordered (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) (s : A (B.P x).I) :=
  Distribution.tensor (stable B (D.choice x s).pos.key) (stable B (D.choice x s).neg.key)

private theorem ordered_pair (t : (D.E x s).Tests) : ordered D x s (pair t) = (D.E x s).value t := by
  rw [ordered, pair, Distribution.tensor_apply_tensor]
  exact congrArg₂ (· * ·) (stable_side (D.choice x s).pos t.1) (stable_side (D.choice x s).neg t.2)

private theorem connected_partials {k : ProductTest D x s} (hk : k ∈ connectedProducts D x s)
    (T : Distribution (B.group (D.choice x s).pos.key).X)
    (S : Distribution (B.group (D.choice x s).neg.key).X) :
    (∀ z, ¬ B.S.inIdentity (B.P (D.choice x s).pos.key).group z →
      Distribution.partialApplySnd S k z = 0) ∧
    (∀ z, ¬ B.S.inIdentity (B.P (D.choice x s).neg.key).group z →
      Distribution.partialApplyFst T k z = 0) := by
  induction hk using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨t,rfl⟩ := hw
    simp only [pair, Distribution.partialApplySnd_tensor, Distribution.partialApplyFst_tensor]
    constructor
    · intro z hz
      exact (congrArg (S (right t) * ·) (((D.choice x s).pos.atKey rfl t.1).property z hz)).trans
        (mul_zero _)
    · intro z hz
      exact (congrArg (T (left t) * ·) (((D.choice x s).neg.atKey rfl t.2).property z hz)).trans
        (mul_zero _)
  | zero => simp
  | add w v _ _ hw hv =>
    simp only [map_add, Submodule.coe_add, Pi.add_apply]
    exact ⟨fun z hz => by rw [hw.1 z hz, hv.1 z hz, add_zero],
      fun z hz => by rw [hw.2 z hz, hv.2 z hz, add_zero]⟩
  | smul c w _ hw =>
    simp only [map_smul, Submodule.coe_smul_of_tower, Pi.smul_apply]
    exact ⟨fun z hz => by rw [hw.1 z hz, smul_zero],fun z hz => by rw [hw.2 z hz, smul_zero]⟩

private theorem zero (H : Y.KernelRows) (hp : D.ECR1 (D.choice x s).pos.key)
    (hn : D.ECR1 (D.choice x s).neg.key) {k : ProductTest D x s} (hk : k ∈ connectedProducts D x s)
    (he : ∀ δ, Y.groupOrbits.target δ k = 0) : ordered D x s k = 0 := by
  let T := stable B (D.choice x s).pos.key
  let S := stable B (D.choice x s).neg.key
  let f : B.S.ConnectedTest (B.P (D.choice x s).pos.key).group :=
    ⟨Distribution.partialApplySnd S k, (connected_partials hk T S).1⟩
  refine stable_zero hp f (H.pos f fun δ => ?_)
  let t : B.S.ConnectedTest (B.P (D.choice x s).neg.key).group :=
    ⟨Distribution.partialApplyFst (Y.posRow δ) k, (connected_partials hk (Y.posRow δ) S).2⟩
  change Distribution.tensor (Y.posRow δ) S k = 0
  rw [Distribution.tensor_fubini]
  refine stable_zero hn t (H.neg δ t ?_)
  rintro ε ⟨c,hc⟩
  have e : Distribution.tensor (Y.posRow ε) (Y.negRow ε) k = 0 := he ε
  rw [hc, Distribution.tensor_apply, LinearMap.smul_apply, smul_eq_mul,
    ← Distribution.tensor_apply, Distribution.tensor_fubini] at e
  exact (mul_eq_zero.mp e).resolve_left c.ne_zero

private theorem sum_mem {n : ℕ} (h : Fin n → (D.E x s).Tests) :
    (∑ j, pair (h j)) ∈ connectedProducts D x s :=
  Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨h j,rfl⟩

/-- On finite sums of connected pairs, regular orbital values determine
the sum of the factor characters before the ambient character relation. -/
theorem sum_eq (H : Y.KernelRows) (hp : D.ECR1 (D.choice x s).pos.key)
    (hn : D.ECR1 (D.choice x s).neg.key) {n m : ℕ}
    (h : Fin n → (D.E x s).Tests) (k : Fin m → (D.E x s).Tests)
    (he : ∑ j, Y.targetVector (h j) = ∑ j, Y.targetVector (k j)) :
    ∑ j, (D.E x s).value (h j) = ∑ j, (D.E x s).value (k j) := by
  have hd := H.zero hp hn ((connectedProducts D x s).sub_mem (sum_mem h) (sum_mem k)) (by
    intro δ
    rw [map_sub, map_sum, map_sum, sub_eq_zero]
    simpa only [Finset.sum_apply, Y.targetVector_eq] using congrFun he δ)
  simpa only [map_sub, map_sum, ordered_pair, sub_eq_zero] using hd

end KernelRows
end Langlands.Endoscopy.Classification.PacketTable.Transfers.OrderedCuts
