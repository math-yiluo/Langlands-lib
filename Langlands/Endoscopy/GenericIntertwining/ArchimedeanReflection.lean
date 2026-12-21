import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassicalGroups
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOuterPairs

/-! # The orthogonal reflection and transport on the special group -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura
open SelfDualBlocks EvenOrthogonal.MatrixModel
open scoped _root_.Matrix

variable (m : ℕ) (split : Bool) (K : Type*) [RCLike K]

/-- Exchange the two middle split coordinates, or negate the second definite coordinate. -/
def reflection : GeneralLinear (SplitBC.size .sp (m+1)) K :=
  if split then swapMatrix m else monomial 1 (fun y => if y = mid' m then -1 else 1)

theorem reflection_mem : reflection m split K ∈ evenO m split K := by
  rw [mem_isometries]
  cases split with
  | true =>
    exact monomial_transpose_mul_monomial (Equiv.swap (mid m) (mid' m)) Fin.revPerm
      (1 : Coord m → Kˣ) 1 (fun y => swap_rev y) (fun y => by simp)
  | false =>
    let c : Coord m → Kˣ := fun y => if y = mid' m then -1 else 1
    have hc : ∀ y, (c (pairPerm m y) : K) * c y * ((1 : Coord m → Kˣ) y : K) =
        ((1 : Coord m → Kˣ) y : K) := by
      intro y
      have h : pairPerm m y = mid' m ↔ y = mid' m := by
        constructor
        · intro he
          exact (pairPerm m).injective (he.trans (pairPerm_mid' m).symm)
        · rintro rfl
          exact pairPerm_mid' m
      by_cases hy : y = mid' m <;> simp [c, h, hy, pairPerm_mid']
    exact monomial_transpose_mul_monomial 1 (pairPerm m) c 1 (fun _ => rfl) hc

theorem reflection_det : (reflection m split K).val.det = -1 := by
  cases split
  · change (monomial 1 (fun y => if y = mid' m then -1 else 1) : GeneralLinear _ K).val.det = -1
    rw [det_monomial, Finset.prod_eq_single (mid' m)]
    · simp
    · intro y _ h
      simp [h]
    · simp
  · exact det_swapMatrix

theorem reflection_inv : (reflection m split K)⁻¹ = reflection m split K := by
  apply Units.ext
  ext i j
  cases split
  · simp only [reflection, Bool.false_eq_true, ↓reduceIte, monomial_inv_apply, monomial_apply,
      Equiv.Perm.one_apply]
    by_cases h : i = j
    · subst j
      by_cases h' : i = mid' m <;> simp [h']
    · simp [h, Ne.symm h]
  · simp only [reflection, ↓reduceIte, swapMatrix, monomial_inv_apply, monomial_apply]
    have h : j = Equiv.swap (mid m) (mid' m) i ↔ i = Equiv.swap (mid m) (mid' m) j := by
      constructor <;> intro h <;> rw [h, Equiv.swap_apply_self]
    simp [h]

theorem reflection_unitary : (reflection m split K).valᴴ = ((reflection m split K)⁻¹).val := by
  cases split
  · unfold reflection
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply signed_unitary
    intro i
    split <;> simp
  · exact signed_unitary _ _ (fun _ => Or.inl rfl)

/-- The element of the full group. -/
def epsilon : evenO m split K := ⟨_, reflection_mem m split K⟩

@[simp] theorem epsilon_inv : (epsilon m split K)⁻¹ = epsilon m split K :=
  Subtype.ext (reflection_inv m split K)

theorem epsilon_square : epsilon m split K * epsilon m split K = 1 :=
  inv_eq_iff_mul_eq_one.mp (epsilon_inv m split K)

/-- The special orthogonal subgroup embedded in the full orthogonal group. -/
def specialIncl : evenSO m split K →* evenO m split K := Subgroup.inclusion inf_le_left

theorem epsilon_outside (x : evenSO m split K) : epsilon m split K ≠ specialIncl m split K x := by
  intro h
  have hd : (reflection m split K).val.det = 1 := by
    change (epsilon m split K).val.val.det = 1
    rw [h]
    exact congrArg Units.val (MonoidHom.mem_ker.mp x.property.2)
  rw [reflection_det] at hd
  norm_num at hd

theorem epsilon_cover (g : evenO m split K) :
    (∃ x, g = specialIncl m split K x) ∨ (∃ x, g = epsilon m split K * specialIncl m split K x) := by
  rcases det_cases (evenGram m split K) g.property with h | h
  · exact Or.inl ⟨⟨g, g.property, MonoidHom.mem_ker.mpr (Units.ext h)⟩, rfl⟩
  · let y := epsilon m split K * g
    have hd : y.val.val.det = 1 := by
      change ((reflection m split K).val * g.val.val).det = 1
      rw [Matrix.det_mul, reflection_det, h, neg_mul_neg, one_mul]
    refine Or.inr ⟨⟨y, y.property, MonoidHom.mem_ker.mpr (Units.ext hd)⟩, ?_⟩
    change g = epsilon m split K * (epsilon m split K * g)
    rw [← mul_assoc, epsilon_square, one_mul]

private def twistAux (x : evenSO m split K) : evenSO m split K :=
  let a := reflection m split K
  ⟨a * x.val * a⁻¹,
    (evenO m split K).mul_mem ((evenO m split K).mul_mem (reflection_mem m split K) x.property.1)
      ((evenO m split K).inv_mem (reflection_mem m split K)), by
        apply MonoidHom.mem_ker.mpr
        rw [map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp x.property.2, mul_one, mul_inv_cancel]⟩

private theorem twistAux_twice (x : evenSO m split K) :
    twistAux m split K (twistAux m split K x) = x := by
  apply Subtype.ext
  let a := reflection m split K
  change a * (a * x.val * a⁻¹) * a⁻¹ = x.val
  have ha : a⁻¹ = a := reflection_inv m split K
  have haa : a * a = 1 := inv_eq_iff_mul_eq_one.mp ha
  rw [ha, mul_assoc a x.val a, ← mul_assoc a a, haa, one_mul, mul_assoc, haa, mul_one]

/-- The determinant-minus-one automorphism of the special group. -/
def epsilonTwist : evenSO m split K ≃* evenSO m split K where
  toFun := twistAux m split K
  invFun := twistAux m split K
  left_inv := twistAux_twice m split K
  right_inv := twistAux_twice m split K
  map_mul' x y := Subtype.ext (map_mul (MulAut.conj (reflection m split K)) x.val y.val)

theorem epsilon_conj (x : evenSO m split K) :
    specialIncl m split K (epsilonTwist m split K x) =
      epsilon m split K * specialIncl m split K x * epsilon m split K := by
  apply Subtype.ext
  change reflection m split K * x.val * (reflection m split K)⁻¹ =
    reflection m split K * x.val * reflection m split K
  rw [reflection_inv]

section Realizations

variable [IsModuleTopology ℝ (evenMat m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)

def compactEpsilon : (evenModel m split K hp).full.maximalCompact :=
  ⟨epsilon m split K, by
    rw [RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self]
    change (reflection m split K).valᴴ * (reflection m split K).val = 1
    rw [reflection_unitary, Units.inv_mul]⟩

abbrev evenInclusion := specialInclusion _ (evenModel m split K hp) rfl

theorem epsilon_pullback (x : evenSO m split K) :
    (evenInclusion m split K hp).inc (epsilonTwist m split K x) =
      (compactEpsilon m split K hp : evenO m split K)⁻¹ * (evenInclusion m split K hp).inc x *
        compactEpsilon m split K hp := by
  change specialIncl m split K (epsilonTwist m split K x) =
    (epsilon m split K)⁻¹ * specialIncl m split K x * epsilon m split K
  rw [epsilon_inv, epsilon_conj]

/-- Action on special orthogonal pairs by the compact representative in the full group. -/
def epsilonPair (P : ParabolicPair (specialGroup _ (evenModel m split K hp) rfl)) :=
  (evenInclusion m split K hp).outer P (compactEpsilon m split K hp)

end Realizations
end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
