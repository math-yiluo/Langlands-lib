import Langlands.Ngo.KostantSpan

/-! # Partial derivatives at a generic toral point of the translated family -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme MvPolynomial
open scoped Langlands.GroupScheme.Lie.FieldLie
universe u
namespace Langlands.Ngo.Kostant

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {A : Type u} [CommRing A] [Algebra k A] {κ : Type} [Fintype κ]
  (p : SplitPinning G)

/-- The simultaneous polynomial in centralizer variables and toral variables. -/
def mixed (c v : κ → Additive (lieKernel G k)) (P : adjointInvariants G) :
    MvPolynomial (κ ⊕ κ) k :=
  Lie.evaluation G (MvPolynomial (κ ⊕ κ) k)
    (family p c v (fun i => X (.inl i)) (fun i => X (.inr i))) P.val

lemma mixed_eval (c v : κ → Additive (lieKernel G k)) (P : adjointInvariants G)
    (a : κ ⊕ κ → A) : aeval a (mixed p c v P) =
      Lie.evaluation G A (family p c v (fun i => a (.inl i)) (fun i => a (.inr i))) P.val := by
  rw [mixed, eval_map, map_family]
  congr 3 <;> funext i <;> exact aeval_X a _

lemma toral_eval (v : κ → Additive (lieKernel G k)) (P : adjointInvariants G)
    (a : κ → A) : aeval a (Lie.evaluation G (MvPolynomial κ k) (combine v X) P.val) =
      Lie.evaluation G A (combine v a) P.val := by
  rw [eval_map, map_combine]
  congr 3
  funext i
  exact aeval_X a i

lemma combine_zero (A : Type u) [CommRing A] [Algebra k A] (c : κ → Additive (lieKernel G k)) :
    combine c (fun _ => (0 : A)) = 0 := by simp [combine]

variable [DecidableEq κ]

open TrivSqZeroExt

private lemma combine_perturb (v : κ → Additive (lieKernel G k)) (b : κ → A) (ε : A) (j : κ) :
    combine v (fun i => b i + if i = j then ε else 0) = combine v b + ε • extend A (v j) := by
  simp only [combine, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

private lemma vary_combine (v : κ → Additive (lieKernel G k)) (b : κ → A) (j : κ) :
    combine v (vary b j) = combine v (fun i => inl (b i) : κ → DualNumber A) +
      (inr 1 : DualNumber A) • extend (DualNumber A) (v j) := by
  rw [← combine_perturb]
  congr 1
  funext i
  unfold vary dual
  split <;> simp

set_option synthInstance.maxHeartbeats 80000 in
private lemma jet_toral (v : κ → Additive (lieKernel G k)) (b : κ → A) (j : κ) :
    jet (extend A (principalMinus p) + combine v b) (extend A (v j)) =
      extend (DualNumber A) (principalMinus p) + combine v (vary b j) := by
  rw [jet, (lieKernelMapLinear G _).map_add, map_extend, map_extend, map_combine,
    vary_combine]
  exact add_assoc _ _ _

set_option synthInstance.maxHeartbeats 80000 in
private lemma jet_left (c v : κ → Additive (lieKernel G k)) (b : κ → A) (j : κ) :
    let a := vary (Sum.elim (fun _ : κ => (0 : A)) b) (Sum.inl j)
    jet (extend A (principalMinus p) + combine v b) (extend A (c j)) =
      family p c v (fun i => a (.inl i)) (fun i => a (.inr i)) := by
  dsimp only
  have h₁ : (fun i => vary (Sum.elim (fun _ : κ => (0 : A)) b) (Sum.inl j) (Sum.inl i)) =
      vary (fun _ => (0 : A)) j := by funext i; simp [vary]
  have h₂ : (fun i => vary (Sum.elim (fun _ : κ => (0 : A)) b) (Sum.inl j) (Sum.inr i)) =
      fun i => (inl (b i) : DualNumber A) := by funext i; simp [vary, dual]
  rw [h₁, h₂, jet, (lieKernelMapLinear G _).map_add, map_extend, map_extend, map_combine,
    family, vary_combine]
  have hz : combine c (fun _ => (inl 0 : DualNumber A)) = 0 := by
    simp only [inl_zero, combine_zero]
  rw [hz, zero_add]
  exact add_right_comm _ _ _

variable {v : κ → Additive (lieKernel G k)} (P : adjointInvariants G) (b : κ → A)
  (D : Additive (lieKernel G A) →ₗ[A] A)
  (hD : ∀ y, Lie.evaluation G (DualNumber A) (jet (extend A (principalMinus p) + combine v b) y)
    P.val = dual (Lie.evaluation G A (extend A (principalMinus p) + combine v b) P.val) (D y))

include hD in
private lemma partial_toral (hv : ∀ i, v i ∈ principalGrade p 0) (j : κ) :
    aeval b (pderiv j (Lie.evaluation G (MvPolynomial κ k) (combine v X) P.val)) =
      D (extend A (v j)) := by
  have h := vary_aeval b j (Lie.evaluation G (MvPolynomial κ k) (combine v X) P.val)
  rw [toral_eval, ← contract p hv P, ← jet_toral p, hD] at h
  exact (dual_snd _ _).symm.trans ((congrArg TrivSqZeroExt.snd h.symm).trans (dual_snd _ _))

include hD in
private lemma partial_left (c : κ → Additive (lieKernel G k)) (j : κ) :
    aeval (Sum.elim (fun _ : κ => (0 : A)) b) (pderiv (.inl j) (mixed p c v P)) =
      D (extend A (c j)) := by
  have h := vary_aeval (Sum.elim (fun _ : κ => (0 : A)) b) (.inl j) (mixed p c v P)
  rw [mixed_eval, ← jet_left p, hD] at h
  exact (dual_snd _ _).symm.trans ((congrArg TrivSqZeroExt.snd h.symm).trans (dual_snd _ _))

/-- The centralizer partials are independent on the generic translate of the torus. -/
theorem mixed_det (borel : PrincipalBorelStatement.{u}) (hc : GoodCharacteristic k p.base)
    (c : Module.Basis κ k (principalCentralizer p)) (hv : ∀ i, v i ∈ principalGrade p 0)
    (P : κ → adjointInvariants G)
    (hn : (Matrix.of fun i j => pderiv j
      (Lie.evaluation G (MvPolynomial κ k) (combine v X) (P i).val)).det ≠ 0) :
    (Matrix.of fun i j => aeval (Sum.elim (fun _ : κ => (0 : MvPolynomial κ k)) X)
      (pderiv (.inl j) (mixed p (fun l => (c l).val) v (P i)))).det ≠ 0 := by
  let R := MvPolynomial κ k
  choose D hD using fun i => differential (extend R (principalMinus p) + combine v X) (P i).val
  have he (i j) := partial_toral p (P i) X (D i) (hD i) hv j
  simp only [aeval_X_left_apply] at he
  simp_rw [he] at hn
  simp_rw [partial_left p _ X _ (hD _)]
  exact det_centralizer p borel hc c v hv X P D hD hn

end Langlands.Ngo.Kostant
