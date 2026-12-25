import Langlands.Stabilization.Local.Weighted.Expansions.EndoscopicLaws

/-! # Evaluation and lattice regrouping of endoscopic coefficients

Proof of `EndoscopicLawsStatement`, after Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, II.3.8 (pp. 292–294) and the
proof of the proposition of II.3.9 (pp. 295–296). -/

open Classical Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w x y z

variable {A : Tests.{u,v}} {W : Type w} [Group W] [TopologicalSpace W]
  {F : Type y} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {I K : Type} [Fintype I] [Fintype K]
  {p : Filter A.Index} {L : WeightedTransfer A W} {X : CoefficientTransfer p L F I K}
  {N : ℕ}

/-- The identity case of II.3.8: the weighted nonidentity terms of `rhoIdentityJ`
cancel the corrections in `sigmaJ`, leaving the ordinary coefficient on stable
inputs. The cancellation takes place in the ordinary quotient. -/
lemma rhoIdentityJ_eq {s : A.Index → A.Index →₀ ℂ} (D : StableRow.{u,v,w,x,y,z} p s F N I W)
    (J : Submodule ℤ (I → ℤ)) : rhoIdentityJ D J = D.rho J := by
  let P := contributes D.E D.S' D.n J
  let g := fun i => endoscopicFactor (D.E i).datum.IsElliptic 1 (matrixCenterIndex (D.E i).datum) •
    D.projected i J
  have hz : ∑ i : {i // ¬P i}, g i.val = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [g, StableRow.projected, show ¬contributes D.E D.S' D.n J i.val from i.property]
  change D.sigma J + ∑ i, g i = D.rho J
  rw [← Fintype.sum_subtype_add_sum_subtype P g, hz, add_zero]
  rw [StableRow.sigma, sigmaJ, add_assoc, ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
  · rfl
  intro i _
  simp only [g, StableRow.projected,
    dite_eq_left (show contributes D.E D.S' D.n J i.val from i.property)]
  rw [← add_smul, neg_add_cancel, zero_smul]

namespace EndoscopicRow
variable (R : EndoscopicRow.{u,v,w,x,y} X N) (δ : stableFibre X.p' X.s)
  (w : Module.Dual ℂ (geometricAt A p ⧸ orbitalAnn p R.r))

/-- At most one class of an elliptic parameter lies over a given lattice,
because the integral pullback is injective on submodules. -/
lemma above_card (i : R.U) (J : Submodule ℤ (I → ℤ)) : (R.above i J).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  apply Submodule.map_injective_of_injective (f := integralPull X.M) X.inj
  exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm

/-- Evaluating a pulled back and transferred tensor gives the pullback of the
evaluation against the functional composed with transfer. -/
private lemma pair_pull (i : R.U) (J : Submodule ℤ (I → ℤ)) (J' : R.above i J)
    (v : rationalU F N (R.S' i) R.n J'.val ⊗[ℂ]
      (stableFibre X.p' X.s ⧸ stableAnn X.p' X.s (R.r' i))) :
    let t := X.quotient R.r (R.E i) (R.r' i) (R.square i)
    pairGerm w (TensorProduct.map (R.pull i J J') t v) = X.e (pairGerm (w.comp t) v) := by
  intro t
  induction v using TensorProduct.inductionOn with
  | add v u hv hu => simp only [map_add, hv, hu]
  | tmul g q =>
    rw [TensorProduct.map_tmul]
    change w (t q) • X.e g.val = X.e (w (t q) • g.val)
    exact (map_smul X.e _ _).symm

/-- Evaluation of `rhoEndoscopicJ` at one lattice class. -/
lemma pair_sum (J : Submodule ℤ (I → ℤ)) : pairGerm w (rhoEndoscopicJ R J δ) =
    ∑ i, matrixEndoscopicFactor L.datum (R.E i).datum • ∑ J' ∈ R.above i J, R.value i J' δ w := by
  simp only [rhoEndoscopicJ, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_attach (R.above i J) (fun J' => R.value i J' δ w)]
  congr 1
  refine Finset.sum_congr rfl fun J' _ => ?_
  rw [value, stableValue, dite_eq_left (Finset.mem_filter.mp J'.property).1]
  exact R.pair_pull w i J J' _

/-- The sum of the evaluations over all lattice classes, regrouped by the
image of each endoscopic class. -/
lemma pair_classes : (∑ J ∈ classes R.S R.n, pairGerm w (rhoEndoscopicJ R J δ)) =
    ∑ i, matrixEndoscopicFactor L.datum (R.E i).datum •
      ∑ J' ∈ classes (R.S' i) R.n, R.value i J' δ w := by
  simp_rw [R.pair_sum δ w]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.smul_sum]
  exact congrArg (_ • ·) (Finset.sum_fiberwise_of_maps_to (R.classMap i) (fun J' => R.value i J' δ w))

end EndoscopicRow

/-- The identity case, uniqueness of a class over a lattice, transfer on
representatives and the evaluation identities of II.3.8, with the lattice
regrouping of II.3.9. -/
theorem endoscopicLaws : EndoscopicLawsStatement.{u,v,w,x,y,z} := by
  intro A p F _ _ _ _ _ N I _ W _ _
  refine ⟨fun _ => rhoIdentityJ_eq, ?_⟩
  intro K _ L X R
  exact ⟨R.above_card, fun _ _ => rfl, fun δ w => ⟨R.pair_sum δ w, R.pair_classes δ w⟩⟩

end Langlands.Stabilization.Local.Weighted.Expansions
