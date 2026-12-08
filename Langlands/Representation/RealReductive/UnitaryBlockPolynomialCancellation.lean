import Langlands.Representation.RealReductive.UnitaryCollisionRootCoordinates

/-!
# Lower-degree cancellation at unitary collision points

Multiplying a polynomial by a smooth function invariant under the reference
Weyl stabilizer and taking the collision derivative defines an alternating
functional on angle polynomials. Its degree threshold is the sum of the
triangular degrees of the collision blocks.
-/

open Function MvPolynomial
open scoped Classical ContDiff

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (θ₀ : TorusAngles ι n)

local notation "Angles" => TorusAngles ι n
local notation "d" => (fun (i : ι) (k : Fin n) => circlePoint (θ₀ (i, k)))
local notation "Coordinates" =>
  (Σ b : UnitaryDiagonalBlockIndex d, Fin (unitaryDiagonalBlockRank d b))
local notation "Polynomials" => MvPolynomial Coordinates ℝ
local notation "D" => collisionDerivative ι n θ₀

private def weightedBlockPolynomial (a : Angles → ℂ) (P : Polynomials) (x : Angles) : ℂ :=
  a x * (eval (x ∘ unitaryBlockCoordinateEquiv d) P : ℝ)

omit [DecidableEq ι] in
private theorem contDiff_weightedBlockPolynomial {a : Angles → ℂ} (ha : ContDiff ℝ ∞ a)
    (P : Polynomials) : ContDiff ℝ ∞ (weightedBlockPolynomial θ₀ a P) := by
  have hP : ContDiff ℝ ∞
      (fun x : Angles => eval (x ∘ unitaryBlockCoordinateEquiv d) P) := by
    induction P using MvPolynomial.induction_on' with
    | monomial e r =>
      simp only [eval_monomial, Finsupp.prod, comp_apply]
      exact contDiff_const.mul (contDiff_prod fun _ _ => (contDiff_apply ℝ _ _).pow _)
    | add P Q hP hQ =>
      simpa only [map_add] using hP.add hQ
  exact ha.mul (Complex.ofRealCLM.contDiff.comp hP)

/-- Take the collision derivative at zero of a polynomial in block coordinates
after multiplication by a fixed smooth function. -/
def unitaryWeightedBlockCollisionDerivative (a : Angles → ℂ)
    (ha : ContDiff ℝ ∞ a) : Polynomials →ₗ[ℝ] ℂ where
  toFun P := D (weightedBlockPolynomial θ₀ a P) 0
  map_add' P Q := by
    have he : weightedBlockPolynomial θ₀ a (P + Q) =
        weightedBlockPolynomial θ₀ a P + weightedBlockPolynomial θ₀ a Q := by
      funext x
      simp [weightedBlockPolynomial, mul_add]
    rw [he]
    unfold collisionDerivative
    rw [iteratedFDeriv_add_apply
      ((contDiff_weightedBlockPolynomial θ₀ ha P).contDiffAt.of_le (by simp))
      ((contDiff_weightedBlockPolynomial θ₀ ha Q).contDiffAt.of_le (by simp))]
    rfl
  map_smul' c P := by
    have he : weightedBlockPolynomial θ₀ a (c • P) =
        fun x => (c : ℂ) * weightedBlockPolynomial θ₀ a P x := by
      funext x
      simp [weightedBlockPolynomial, Algebra.smul_def, mul_left_comm]
    rw [he, collisionDerivative_const_mul _ _
      (contDiff_weightedBlockPolynomial θ₀ ha P).contDiffAt, Complex.real_smul, RingHom.id_apply]

private theorem unitaryWeightedBlockCollisionDerivative_swap (dec : DecidableEq Coordinates)
    {a : Angles → ℂ} (ha : ContDiff ℝ ∞ a)
    (haW : ∀ w : UnitaryWeylGroup ι n, (∀ i k, d i (w i k) = d i k) →
      ∀ x, a (permuteUnitaryAngles w x) = a x)
    (b : UnitaryDiagonalBlockIndex d) (k l : Fin (unitaryDiagonalBlockRank d b)) (hkl : k ≠ l)
    (P : Polynomials) :
    unitaryWeightedBlockCollisionDerivative θ₀ a ha
      (rename (@Equiv.swap Coordinates dec ⟨b, k⟩ ⟨b, l⟩) P) =
      -unitaryWeightedBlockCollisionDerivative θ₀ a ha P := by
  let : DecidableEq Coordinates := dec
  let e := unitaryBlockCoordinateEquiv d
  let u := unitaryClusterCoordinates (d b.1) ⟨b.2, k⟩
  let v := unitaryClusterCoordinates (d b.1) ⟨b.2, l⟩
  let w : UnitaryWeylGroup ι n := Function.update (fun _ => 1) b.1 (Equiv.swap u v)
  let s := @Equiv.swap Coordinates dec ⟨b, k⟩ ⟨b, l⟩
  have huv : u ≠ v := fun h =>
    hkl (eq_of_heq (Sigma.mk.inj_iff.mp ((unitaryClusterCoordinates (d b.1)).injective h)).2)
  have hd : d b.1 u = d b.1 v :=
    (apply_unitaryClusterCoordinates (d b.1) b.2 k).trans
      (apply_unitaryClusterCoordinates (d b.1) b.2 l).symm
  have hw (i : ι) (j : Fin n) : d i (w i j) = d i j := by
    by_cases hi : i = b.1
    · subst i
      rcases eq_or_ne j u with rfl | hu
      · simpa only [w, Function.update_self, Equiv.swap_apply_left] using hd.symm
      rcases eq_or_ne j v with rfl | hv
      · simpa only [w, Function.update_self, Equiv.swap_apply_right] using hd
      · simp only [w, Function.update_self, Equiv.swap_apply_of_ne_of_ne hu hv]
    · simp [w, hi]
  have hmap (q : ι × Fin n) : Equiv.swap (b.1, u) (b.1, v) q = (q.1, w q.1 q.2) := by
    obtain ⟨i, j⟩ := q
    by_cases hi : i = b.1
    · subst i
      rcases eq_or_ne j u with rfl | hu
      · simp [w]
      rcases eq_or_ne j v with rfl | hv
      · simp [w]
      · have hu' : (b.1, j) ≠ (b.1, u) := fun h => hu (congrArg Prod.snd h)
        have hv' : (b.1, j) ≠ (b.1, v) := fun h => hv (congrArg Prod.snd h)
        simp [w, Equiv.swap_apply_of_ne_of_ne hu hv, Equiv.swap_apply_of_ne_of_ne hu' hv']
    · have hu' : (i, j) ≠ (b.1, u) := fun h => hi (congrArg Prod.fst h)
      have hv' : (i, j) ≠ (b.1, v) := fun h => hi (congrArg Prod.fst h)
      simp [w, hi, Equiv.swap_apply_of_ne_of_ne hu' hv']
  have he (q : Coordinates) : e (s q) = ((e q).1, w (e q).1 (e q).2) := by
    exact (e.injective.map_swap ⟨b, k⟩ ⟨b, l⟩ q).trans (hmap (e q))
  have hperm : weightedBlockPolynomial θ₀ a (rename s P) =
      weightedBlockPolynomial θ₀ a P ∘ permuteUnitaryAngles w := by
    funext x
    have heval : (x ∘ e) ∘ s = permuteUnitaryAngles w x ∘ e := by
      funext q
      simp only [comp_apply, he, permuteUnitaryAngles]
    simp only [weightedBlockPolynomial, eval_rename, comp_apply, haW w hw x]
    exact congrArg (fun y : Coordinates → ℝ => a x * (eval y P : ℝ)) heval
  have hsign : unitaryWeylSign w = -1 := by
    unfold unitaryWeylSign
    rw [Finset.prod_eq_single b.1]
    · simp [w, Equiv.Perm.sign_swap huv]
    · intro i _ hi
      simp [w, hi]
    · simp
  change D (weightedBlockPolynomial θ₀ a (rename s P)) 0 = -D (weightedBlockPolynomial θ₀ a P) 0
  rw [hperm, collisionDerivative_comp_preserving_spectrum θ₀ w hw
    (contDiff_weightedBlockPolynomial θ₀ ha P), hsign, neg_one_mul]

/-- The collision derivative annihilates an invariant smooth multiplier
times a polynomial of degree lower than the collision derivative order. -/
theorem unitaryWeightedBlockCollisionDerivative_eq_zero_of_totalDegree_lt
    {a : Angles → ℂ} (ha : ContDiff ℝ ∞ a)
    (haW : ∀ w : UnitaryWeylGroup ι n, (∀ i k, d i (w i k) = d i k) →
      ∀ x, a (permuteUnitaryAngles w x) = a x)
    {P : Polynomials} (hP : P.totalDegree < (collisionRoots ι n θ₀).card) :
    unitaryWeightedBlockCollisionDerivative θ₀ a ha P = 0 := by
  rw [collisionRoots_card_eq_blockVandermondeDegree] at hP
  refine linearMap_eq_zero_of_blockAlternating_of_totalDegree_lt (unitaryDiagonalBlockRank d)
    (unitaryWeightedBlockCollisionDerivative θ₀ a ha) ?_ hP
  intro b k l hkl Q
  exact unitaryWeightedBlockCollisionDerivative_swap θ₀ _ ha haW b k l hkl Q

/-- The same cancellation for polynomials written in the original coordinates. -/
theorem collisionDerivative_mul_polynomial_eq_zero_of_totalDegree_lt
    {a : Angles → ℂ} (ha : ContDiff ℝ ∞ a)
    (haW : ∀ w : UnitaryWeylGroup ι n, (∀ i k, d i (w i k) = d i k) →
      ∀ x, a (permuteUnitaryAngles w x) = a x)
    {P : MvPolynomial (ι × Fin n) ℝ} (hP : P.totalDegree < (collisionRoots ι n θ₀).card) :
    D (fun x => a x * (eval x P : ℝ)) 0 = 0 := by
  let e := unitaryBlockCoordinateEquiv d
  have hdeg : (rename e.symm P).totalDegree < (collisionRoots ι n θ₀).card :=
    (totalDegree_rename_le _ _).trans_lt hP
  have h := unitaryWeightedBlockCollisionDerivative_eq_zero_of_totalDegree_lt θ₀ ha haW hdeg
  change D (weightedBlockPolynomial θ₀ a (rename e.symm P)) 0 = 0 at h
  have he : weightedBlockPolynomial θ₀ a (rename e.symm P) =
      fun x => a x * (eval x P : ℝ) := by
    funext x
    unfold weightedBlockPolynomial
    rw [eval_rename]
    have hx : (x ∘ e) ∘ e.symm = x := funext fun _ => by simp
    exact congrArg (fun y : (ι × Fin n) → ℝ => a x * (eval y P : ℝ)) hx
  rwa [he] at h

end

end Langlands.RealReductive
