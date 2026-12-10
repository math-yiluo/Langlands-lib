import Langlands.Analysis.CoordinateVandermondePairing
import Langlands.Representation.RealReductive.UnitaryLieCompactRootPairing

/-!
# Vandermonde pairings for unitary roots

The full and compact root products are coordinate block Vandermondes.
Applying each polynomial's differential operator to its function of
angles gives its corresponding root-direction derivative.
-/

open Langlands.Analysis Langlands.Shimura MvPolynomial
open scoped BigOperators Classical ContDiff Nat

namespace Langlands.RealReductive

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {n : ℕ}

local notation "Angles" => TorusAngles ι n
local notation "Roots" => ι × Fin n × Fin n
local notation "Polynomials" => MvPolynomial (ι × Fin n) ℂ
local notation "AllRoots" => collisionRoots ι n (0 : Angles)

/-- The product of coordinate differences for the indicated roots. -/
def unitaryLieRootPolynomial (s : Finset Roots) : Polynomials :=
  ∏ a ∈ s, (X (a.1, a.2.1) - X (a.1, a.2.2))

private theorem contDiff_eval_rootCoordinates (P : Polynomials) :
    ContDiff ℝ ∞ (fun x : Angles => MvPolynomial.eval (fun j => (x j : ℂ)) P) := by
  have hX (j : ι × Fin n) : ContDiff ℝ ∞ (fun x : Angles => (x j : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : ι × Fin n => ℝ) j)
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (contDiff_const : ContDiff ℝ ∞ fun _ : Angles => a)
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | mul_X P j hP => simpa only [map_mul, eval_X] using hP.mul (hX j)

private theorem aeval_coordinateGerm_eq_polynomialGerm (x : Angles) (P : Polynomials) :
    aeval (coordinateGerm x) P =
      SmoothComplexGerm.ofFun (contDiff_eval_rootCoordinates P).contDiffAt := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, ← SmoothComplexGerm.ofFun_const]
    exact (SmoothComplexGerm.ofFun_eq_iff _ _).mpr
      (Filter.Eventually.of_forall fun y => (eval_C (f := fun j => (y j : ℂ)) a).symm)
  | add P Q hP hQ =>
    rw [map_add, hP, hQ, ← SmoothComplexGerm.ofFun_add]
    exact (SmoothComplexGerm.ofFun_eq_iff _ _).mpr
      (Filter.Eventually.of_forall fun y => (map_add (MvPolynomial.eval fun j => (y j : ℂ)) P Q).symm)
  | mul_X P j hP =>
    rw [map_mul, hP, aeval_X, coordinateGerm, ← SmoothComplexGerm.ofFun_mul]
    exact (SmoothComplexGerm.ofFun_eq_iff _ _).mpr
      (Filter.Eventually.of_forall fun y => by simp)

omit [Fintype ι] in
private theorem eval_unitaryLieRootPolynomial (s : Finset Roots) (x : Angles) :
    MvPolynomial.eval (fun j => (x j : ℂ)) (unitaryLieRootPolynomial s) =
      ((∏ a ∈ s, unitaryLieRootGap a x : ℝ) : ℂ) := by
  simp only [unitaryLieRootPolynomial, map_prod, map_sub, eval_X, Complex.ofReal_prod,
    unitaryLieRootGap_apply, Complex.ofReal_sub]

variable [DecidableEq ι]

private theorem iteratedFDeriv_rootGapProduct_eq_pairing (s : Finset Roots) :
    iteratedFDeriv ℝ s.card (fun x : Angles => ((∏ a ∈ s, unitaryLieRootGap a x : ℝ) : ℂ))
        0 (fun j => rootDirection ι n (s.equivFin.symm j)) =
      coordinateGermPolynomialPairing (unitaryLieRootPolynomial s) (unitaryLieRootPolynomial s) := by
  let e := s.equivFin.symm
  let f (a : Roots) : Polynomials := X (a.1, a.2.1) - X (a.1, a.2.2)
  have hP : unitaryLieRootPolynomial s = (List.ofFn fun j => f (e j)).prod := by
    rw [List.prod_ofFn, e.prod_comp (fun a : s => f a), Finset.prod_coe_sort]
    rfl
  have hD (a : Roots) :
      coordinateGermDifferential (0 : Angles) (f a) =
        SmoothComplexGerm.directionalOperator (0 : Angles) (rootDirection ι n a) := by
    have hsingle (j : ι × Fin n) :
        coordinateGermDerivative (0 : Angles) j =
          SmoothComplexGerm.directionalOperator (0 : Angles) (Pi.single j 1) := by
      simp only [coordinateGermDerivative, SmoothComplexGerm.directionalOperator,
        LinearMap.coe_mk, AddHom.coe_mk]
      congr 3
      exact Subsingleton.elim _ _
    simp only [f, rootDirection, map_sub, coordinateGermDifferential_X, hsingle]
  have hproduct : coordinateGermDifferential (0 : Angles) (unitaryLieRootPolynomial s) =
      (List.ofFn fun j => SmoothComplexGerm.directionalOperator (0 : Angles)
        (rootDirection ι n (e j))).prod := by
    rw [hP, map_list_prod, List.map_ofFn]
    exact congrArg List.prod (congrArg List.ofFn (funext fun j => hD (e j)))
  rw [← show (fun x : Angles => MvPolynomial.eval (fun j => (x j : ℂ))
      (unitaryLieRootPolynomial s)) = _ from funext (eval_unitaryLieRootPolynomial s),
    ← SmoothComplexGerm.eval_prod_directionalOperator _
      (contDiff_eval_rootCoordinates (unitaryLieRootPolynomial s)).contDiffAt]
  change _ = SmoothComplexGerm.eval (0 : Angles)
    (coordinateGermDifferential 0 (unitaryLieRootPolynomial s)
      (aeval (coordinateGerm 0) (unitaryLieRootPolynomial s)))
  rw [hproduct, aeval_coordinateGerm_eq_polynomialGerm]

omit [DecidableEq ι] in
private theorem unitaryLieRootPolynomial_all :
    unitaryLieRootPolynomial AllRoots =
      coordinateBlockVandermonde (fun _ : ι => n) (Equiv.sigmaEquivProd ι (Fin n)) := by
  simp only [unitaryLieRootPolynomial, collisionRoots, Pi.zero_apply, and_true,
    Finset.prod_filter, Fintype.prod_prod_type, coordinateBlockVandermonde,
    Equiv.sigmaEquivProd_apply]

/-- The collision derivative of the linear Weyl denominator at zero. -/
theorem collisionDerivative_unitaryLieVandermonde_factorials :
    collisionDerivative ι n 0 unitaryLieVandermonde 0 =
      Complex.I ^ unitaryLieCollisionDegree ι n *
        ∏ _i : ι, (n ! : ℂ) * ∏ j : Fin n, (j.val ! : ℂ) := by
  have hF : ContDiffAt ℝ ∞ (fun x : Angles => ((∏ a ∈ AllRoots, unitaryLieRootGap a x : ℝ) : ℂ))
      (0 : Angles) := (Complex.ofRealCLM.contDiff.comp
        (contDiff_prod fun a _ => (unitaryLieRootGap a).contDiff)).contDiffAt
  unfold collisionDerivative
  rw [show (unitaryLieVandermonde : Angles → ℂ) =
    (Complex.I ^ unitaryLieCollisionDegree ι n) •
      (fun x : Angles => ((∏ a ∈ AllRoots, unitaryLieRootGap a x : ℝ) : ℂ)) by
        ext x
        exact unitaryLieVandermonde_eq_rootGapProduct x,
    iteratedFDeriv_const_smul_apply (hF.of_le (by simp)), smul_apply,
    smul_eq_mul,
    iteratedFDeriv_rootGapProduct_eq_pairing, unitaryLieRootPolynomial_all,
    coordinateGermPolynomialPairing_blockVandermonde]

variable (p : ι → ℕ)
local notation "Pos" i:max => Fin (min n (p i))
local notation "Neg" i:max => Fin (n - min n (p i))
local notation "Split" i:max => signatureSplitFinEquiv n (p i)
local notation "CompactRoots" => unitaryLieCompactRoots (n := n) p

private def compactBlockSize (c : ι × Bool) : ℕ :=
  bif c.2 then n - min n (p c.1) else min n (p c.1)

private def compactSignatureEquiv (i : ι) :
    (Σ b : Bool, Fin (compactBlockSize (n := n) p (i, b))) ≃ Fin n :=
  (Equiv.sigmaCongrRight (fun b => by cases b <;> exact Equiv.refl _)).trans
    ((Equiv.sumEquivSigmaBool (Pos i) (Neg i)).symm.trans (Split i))

private def compactBlockCoordinates :
    (Σ c : ι × Bool, Fin (compactBlockSize (n := n) p c)) ≃ ι × Fin n :=
  Equiv.sigmaAssocProd.trans
    ((Equiv.sigmaCongrRight (compactSignatureEquiv p)).trans (Equiv.sigmaEquivProd ι (Fin n)))

set_option maxHeartbeats 600000 in
omit [DecidableEq ι] in
private theorem unitaryLieRootPolynomial_compact :
    unitaryLieRootPolynomial CompactRoots =
      coordinateBlockVandermonde (compactBlockSize p) (compactBlockCoordinates p) := by
  have hset : CompactRoots = Finset.univ.filter (fun a : Roots =>
      a.2.1 < a.2.2 ∧ (a.2.1.val < p a.1 ↔ a.2.2.val < p a.1)) := by
    ext a
    exact (mem_unitaryLieCompactRoots p a).trans (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and])
  rw [unitaryLieRootPolynomial, hset, Finset.prod_filter, coordinateBlockVandermonde]
  simp only [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  let f (a b : Fin n) : Polynomials :=
    if a < b ∧ (a.val < p i ↔ b.val < p i) then X (i, a) - X (i, b) else 1
  change (∏ a : Fin n, ∏ b : Fin n, f a b) = _
  rw [← (Split i).prod_comp (fun a => ∏ b : Fin n, f a b)]
  have h (a : Pos i ⊕ Neg i) : (∏ b : Fin n, f ((Split i) a) b) =
      ∏ b : Pos i ⊕ Neg i, f ((Split i) a) ((Split i) b) :=
    ((Split i).prod_comp (f ((Split i) a))).symm
  have hp (a b : Pos i) : (Split i) (Sum.inl a) < (Split i) (Sum.inl b) ↔ a < b := Iff.rfl
  have hn (a b : Neg i) : (Split i) (Sum.inr a) < (Split i) (Sum.inr b) ↔ a < b := by
    change min n (p i) + a.val < min n (p i) + b.val ↔ a.val < b.val
    exact Nat.add_lt_add_iff_left
  have hpos (a b : Pos i) : f ((Split i) (Sum.inl a)) ((Split i) (Sum.inl b)) =
      if a < b then X (i, (Split i) (Sum.inl a)) - X (i, (Split i) (Sum.inl b)) else 1 := by
    simp [f, hp, signatureSplitFinEquiv_inl_lt]
  have hneg (a b : Neg i) : f ((Split i) (Sum.inr a)) ((Split i) (Sum.inr b)) =
      if a < b then X (i, (Split i) (Sum.inr a)) - X (i, (Split i) (Sum.inr b)) else 1 := by
    simp [f, hn, not_lt.mpr (signatureSplitFinEquiv_inr_ge _)]
  have hpn (a : Pos i) (b : Neg i) : f ((Split i) (Sum.inl a)) ((Split i) (Sum.inr b)) = 1 := by
    simp [f, signatureSplitFinEquiv_inl_lt, not_lt.mpr (signatureSplitFinEquiv_inr_ge _)]
  have hnp (a : Neg i) (b : Pos i) : f ((Split i) (Sum.inr a)) ((Split i) (Sum.inl b)) = 1 := by
    simp [f, signatureSplitFinEquiv_inl_lt, not_lt.mpr (signatureSplitFinEquiv_inr_ge _)]
  simp only [h, Fintype.prod_sum_type, hpos, hneg, hpn, hnp, Finset.prod_const_one, mul_one,
    one_mul, Fintype.prod_bool]
  exact mul_comm _ _

/-- The compact roots give one Vandermonde pairing for each signature block. -/
theorem unitaryLieCompactRootDerivative_factorials :
    unitaryLieCompactRootDerivative p (fun x : Angles => (unitaryLieCompactRootProduct p x : ℂ))
      0 =
      ∏ i : ι,
        (((min n (p i))! : ℂ) * ∏ j : Pos i, (j.val ! : ℂ)) *
          (((n - min n (p i))! : ℂ) * ∏ j : Neg i, (j.val ! : ℂ)) := by
  change iteratedFDeriv ℝ (CompactRoots).card
    (fun x : Angles => ((∏ a ∈ CompactRoots, unitaryLieRootGap a x : ℝ) : ℂ)) 0
    (fun j => rootDirection ι n ((CompactRoots).equivFin.symm j)) = _
  rw [iteratedFDeriv_rootGapProduct_eq_pairing, unitaryLieRootPolynomial_compact,
    coordinateGermPolynomialPairing_blockVandermonde]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_bool]
  exact mul_comm _ _

end

end Langlands.RealReductive
