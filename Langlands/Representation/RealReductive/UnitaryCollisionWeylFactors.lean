import Langlands.Representation.RealReductive.UnitaryCartan
import Langlands.Representation.RealReductive.UnitaryCentralizerBlocks
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Fin

/-!
# Weyl factors of unitary collision blocks

Permutations fixing a diagonal value act independently on the eigenvalue
blocks. The real stabilizer further preserves the positive and negative
coordinates in each block. The noncompact collision count is the sum of the
products of the two signature sizes.
-/

open scoped BigOperators Classical

namespace Langlands.RealReductive

noncomputable section

private def fiberPermEquiv {α β : Type*} (label : α → β) :
    {w : Equiv.Perm α // ∀ x, label (w x) = label x} ≃
      ∀ b : β, Equiv.Perm {x // label x = b} where
  toFun w b := w.1.subtypePerm fun x => by rw [w.2 x]
  invFun u :=
    let e := Equiv.sigmaFiberEquiv label
    ⟨e.symm.trans ((Equiv.sigmaCongrRight u).trans e), fun x =>
      (u (label x) ⟨x, rfl⟩).property⟩
  left_inv w := by
    apply Subtype.ext
    ext x
    rfl
  right_inv u := by
    funext b
    ext x : 1
    apply Subtype.ext
    obtain ⟨x, rfl⟩ := x
    rfl

variable {n : ℕ} (a : Fin n → ℂ)

/-- A permutation preserving the diagonal entries is a product of
permutations of their fibers. -/
def unitaryClusterWeylEquiv :
    {w : Equiv.Perm (Fin n) // ∀ k, a (w k) = a k} ≃
      ∀ c : UnitaryCluster a, Equiv.Perm (UnitaryClusterFiber a c) :=
  (Equiv.subtypeEquivRight fun _ => forall_congr' fun _ =>
    ⟨Subtype.ext, congrArg Subtype.val⟩).trans (fiberPermEquiv (unitaryClusterLabel a))

private abbrev ClusterPositive (p : ℕ) (c : UnitaryCluster a) :=
  {k : UnitaryClusterFiber a c // k.val.val < p}

private abbrev ClusterNegative (p : ℕ) (c : UnitaryCluster a) :=
  {k : UnitaryClusterFiber a c // ¬ k.val.val < p}

private theorem card_clusterPositive (p : ℕ) (c : UnitaryCluster a) :
    Fintype.card (ClusterPositive a p c) = unitaryClusterSignature a p c := by
  unfold unitaryClusterSignature
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (((unitaryClusterOrderIso a c).toEquiv.subtypeEquiv
    (fun _ => Iff.rfl)).symm)

private theorem card_clusterNegative (p : ℕ) (c : UnitaryCluster a) :
    Fintype.card (ClusterNegative a p c) =
      unitaryClusterSize a c - unitaryClusterSignature a p c := by
  rw [Fintype.card_subtype_compl, card_clusterPositive]

private def signatureClusterPermEquiv (p : ℕ) :
    {w : Equiv.Perm (Fin n) // ∀ k, a (w k) = a k ∧ ((w k).val < p ↔ k.val < p)} ≃
      ∀ c : UnitaryCluster a,
        {u : Equiv.Perm (UnitaryClusterFiber a c) // ∀ k, (u k).val.val < p ↔ k.val.val < p} := by
  let e := unitaryClusterWeylEquiv a
  let signature (w : {w : Equiv.Perm (Fin n) // ∀ k, a (w k) = a k}) : Prop :=
    ∀ k : Fin n, (w.1 k).val < p ↔ k.val < p
  let blockSignature (u : ∀ c : UnitaryCluster a, Equiv.Perm (UnitaryClusterFiber a c)) : Prop :=
    ∀ c k, (u c k).val.val < p ↔ k.val.val < p
  have he (w : {w : Equiv.Perm (Fin n) // ∀ k, a (w k) = a k}) :
      signature w ↔ blockSignature (e w) := by
    constructor
    · intro hw c k
      exact hw k.val
    · intro hw k
      exact hw (unitaryClusterLabel a k) ⟨k, rfl⟩
  refine (Equiv.subtypeEquivRight (fun _ => forall_and)).trans ?_
  refine (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans ?_
  refine (e.subtypeEquiv he).trans ?_
  dsimp only [blockSignature]
  exact Equiv.subtypePiEquivPi (p := fun c (u : Equiv.Perm (UnitaryClusterFiber a c)) =>
    ∀ k, (u k).val.val < p ↔ k.val.val < p)

private theorem card_signatureClusterPerm (p : ℕ) (c : UnitaryCluster a) :
    Fintype.card {u : Equiv.Perm (UnitaryClusterFiber a c) //
      ∀ k, (u k).val.val < p ↔ k.val.val < p} =
      (unitaryClusterSignature a p c).factorial *
        (unitaryClusterSize a c - unitaryClusterSignature a p c).factorial := by
  let label (k : UnitaryClusterFiber a c) := decide (k.val.val < p)
  let e : {u : Equiv.Perm (UnitaryClusterFiber a c) //
      ∀ k, (u k).val.val < p ↔ k.val.val < p} ≃
      ∀ b : Bool, Equiv.Perm {k // label k = b} :=
    (Equiv.subtypeEquivRight fun u => forall_congr' fun k => by
      refine ⟨Bool.decide_congr, fun h => ?_⟩
      rw [← Bool.decide_iff ((u k).val.val < p), ← Bool.decide_iff (k.val.val < p)]
      exact iff_of_eq (congrArg (· = true) h)).trans (fiberPermEquiv label)
  have hpos : Fintype.card {k // label k = true} = unitaryClusterSignature a p c := by
    rw [← card_clusterPositive a p c]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun k => by simp [label])
  have hneg : Fintype.card {k // label k = false} =
      unitaryClusterSize a c - unitaryClusterSignature a p c := by
    rw [← card_clusterNegative a p c]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun k => by simp [label])
  rw [Fintype.card_congr e, Fintype.card_pi, Fintype.prod_bool, Fintype.card_perm,
    Fintype.card_perm, hpos, hneg]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℕ) (θ₀ : TorusAngles ι n)

local notation "d" => (fun i k => circlePoint (θ₀ (i, k)))

/-- The complex Weyl stabilizer cardinal is the product of the factorials of
the eigenvalue block sizes. -/
theorem card_complexStabilizer_eq_prod_unitaryClusterSize_factorial :
    (complexStabilizer ι n θ₀).card =
      ∏ i : ι, ∏ c : UnitaryCluster (d i), (unitaryClusterSize (d i) c).factorial := by
  let e : ↥(complexStabilizer ι n θ₀) ≃
      ∀ i : ι, ∀ c : UnitaryCluster (d i), Equiv.Perm (UnitaryClusterFiber (d i) c) :=
    (Equiv.subtypeEquivRight fun w => by simp [complexStabilizer]).trans
      (Equiv.subtypePiEquivPi.trans (Equiv.piCongrRight fun i => unitaryClusterWeylEquiv (d i)))
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_pi]
  simp only [Fintype.card_pi, Fintype.card_perm]

/-- The real Weyl stabilizer permutes each positive fiber and negative fiber
separately. -/
theorem card_realStabilizer_eq_prod_unitaryClusterSignature_factorial :
    (realStabilizer ι n p θ₀).card =
      ∏ i : ι, ∏ c : UnitaryCluster (d i),
        (unitaryClusterSignature (d i) (p i) c).factorial *
          (unitaryClusterSize (d i) c - unitaryClusterSignature (d i) (p i) c).factorial := by
  let e : ↥(realStabilizer ι n p θ₀) ≃ ∀ i : ι, ∀ c : UnitaryCluster (d i),
      {u : Equiv.Perm (UnitaryClusterFiber (d i) c) //
        ∀ k, (u k).val.val < p i ↔ k.val.val < p i} :=
    (Equiv.subtypeEquivRight fun w => by
      simp only [realStabilizer, complexStabilizer, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [forall_and]).trans (Equiv.subtypePiEquivPi.trans
        (Equiv.piCongrRight fun i => signatureClusterPermEquiv (d i) (p i)))
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_pi]
  simp only [Fintype.card_pi, card_signatureClusterPerm]

/-- The real to complex Weyl factor is the product of the local binomial
weights of the eigenvalue blocks. -/
theorem weylRatio_eq_prod_unitaryClusterWeylRatios :
    weylRatio ι n p θ₀ =
      ∏ i : ι, ∏ c : UnitaryCluster (d i),
        (((unitaryClusterSignature (d i) (p i) c).factorial : ℝ) *
          (unitaryClusterSize (d i) c - unitaryClusterSignature (d i) (p i) c).factorial) /
            (unitaryClusterSize (d i) c).factorial := by
  rw [weylRatio, card_realStabilizer_eq_prod_unitaryClusterSignature_factorial,
    card_complexStabilizer_eq_prod_unitaryClusterSize_factorial]
  push_cast
  simp only [← Finset.prod_div_distrib]

omit [DecidableEq ι] in
/-- Each positive-negative pair in an eigenvalue block contributes exactly
one noncompact collision. -/
theorem noncompactCollisionCount_eq_sum_unitaryClusterSignature :
    noncompactCollisionCount ι n p θ₀ =
      ∑ i : ι, ∑ c : UnitaryCluster (d i),
        unitaryClusterSignature (d i) (p i) c *
          (unitaryClusterSize (d i) c - unitaryClusterSignature (d i) (p i) c) := by
  let S := {r : ι × Fin n × Fin n // r.2.1.val < p r.1 ∧ p r.1 ≤ r.2.2.val ∧
    d r.1 r.2.1 = d r.1 r.2.2}
  let e : S ≃ (Σ i : ι, Σ c : UnitaryCluster (d i),
      ClusterPositive (d i) (p i) c × ClusterNegative (d i) (p i) c) := {
    toFun r := ⟨r.1.1, unitaryClusterLabel (d r.1.1) r.1.2.1,
      ⟨⟨r.1.2.1, rfl⟩, r.2.1⟩,
      ⟨⟨r.1.2.2, Subtype.ext r.2.2.2.symm⟩, not_lt_of_ge r.2.2.1⟩⟩
    invFun u := ⟨(u.1, u.2.2.1.1.1, u.2.2.2.1.1), u.2.2.1.2,
      le_of_not_gt u.2.2.2.2,
      congrArg Subtype.val (u.2.2.1.1.2.trans u.2.2.2.1.2.symm)⟩
    left_inv _ := rfl
    right_inv := by
      rintro ⟨i, c, ⟨⟨k, rfl⟩, hk⟩, ⟨⟨l, hl⟩, hp⟩⟩
      rfl
  }
  change (Finset.univ.filter _).card = _
  rw [← Fintype.card_subtype, Fintype.card_congr e]
  simp only [Fintype.card_sigma, Fintype.card_prod, card_clusterPositive, card_clusterNegative]

end

end Langlands.RealReductive
