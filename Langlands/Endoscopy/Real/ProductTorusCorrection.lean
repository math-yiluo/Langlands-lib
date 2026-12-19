import Langlands.Endoscopy.Real.ProductCentralTests
import Langlands.Endoscopy.Real.ProductTorusDescent
import Langlands.ClassFieldTheory.Local.WeilReciprocityExistenceAssembly

/-! # The finite sign correction and the bound on ramification -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Global Global.CompletionPadic IsDedekindDomain

universe u w
variable {K : Type u} [Field K] [NumberField K] (v : FinitePlace K)

/-- The unramified character taking value `a` at order one. -/
def orderCharacter (a : ℂˣ) : Quasi v :=
  let f : Multiplicative ℤ →* ℂˣ := {
    toFun k := a ^ k.toAdd
    map_one' := zpow_zero a
    map_mul' i j := zpow_add a i.toAdd j.toAdd }
  { f.comp (topologicalData v).orderHom with
    continuous_toFun := (continuous_of_discreteTopology (f := f)).comp
      (LocalClassField.WeilReciprocityExistence.orderHom_continuous_isCompact_ker
        (padicField v) (topologicalData v)).1 }

theorem orderCharacter_apply (a : ℂˣ) (x : (FiniteCompletion K v)ˣ) :
    orderCharacter v a x = a ^ (topologicalData v).ord x := rfl

theorem order_zero_unit (x : (v.adicCompletionIntegers K)ˣ) :
    (topologicalData v).ord x.val.val = 0 := by
  let T := topologicalData v
  let := T.valuativeRel
  let y := Units.map (v.adicCompletionIntegers K).subtype.toMonoidHom x
  have he : Valued.v y.val = 1 :=
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp x.isUnit
  have ho : T.orderHom y = 1 := by
    apply (T.mem_unitSubgroup_iff_orderHom y).mp
    rw [Valuation.mem_unitGroup_iff]
    rw [← map_one (ValuativeRel.valuation (padicField v).Carrier)]
    apply le_antisymm
    · apply (Valuation.Compatible.vle_iff_le _ _).mp
      apply (topologicalData_vle v _ _).mpr
      rw [he, map_one]
    · apply (Valuation.Compatible.vle_iff_le _ _).mp
      apply (topologicalData_vle v _ _).mpr
      rw [he, map_one]
  exact congrArg Multiplicative.toAdd ho

theorem unramified_orderCharacter (a : ℂˣ) : Unramified (orderCharacter v a) := by
  intro x
  rw [orderCharacter_apply]
  change a ^ (topologicalData v).ord x.val.val = 1
  rw [order_zero_unit, zpow_zero]

theorem orderCharacter_square {a : ℂˣ} (ha : a ^ 2 = 1) (x : (FiniteCompletion K v)ˣ) :
    orderCharacter v a x ^ 2 = 1 := by
  rw [orderCharacter_apply, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
    zpow_natCast, ha, one_zpow]

theorem orderCharacter_odd {a : ℂˣ} (ha : a ^ 2 = 1) (x : (FiniteCompletion K v)ˣ)
    (hx : Odd ((topologicalData v).ord x)) : orderCharacter v a x = a := by
  obtain ⟨m, hm⟩ := hx
  rw [orderCharacter_apply, hm, zpow_add, zpow_mul, zpow_ofNat, ha, one_zpow, zpow_one, one_mul]

variable {v} {s : Shape}
namespace CentralTests

variable (T : CentralTests s K) {i : s.I} (hi : s.kind i = .orthogonal)

def diagonalMinus : T.test i := ⟨_, T.minusOne i hi⟩

@[simp] theorem minus_sq : T.diagonalMinus hi ^ 2 = 1 := by
  apply Subtype.ext
  funext v
  change (-1 : ℂˣ) ^ 2 = 1
  simp

theorem value_sq : T.finitePart i (T.diagonalMinus hi) ^ 2 = 1 := by
  rw [← map_pow, T.minus_sq, map_one]

/-- The test group contains only the two constant signs. -/
def Signs (T : CentralTests s K) {i : s.I} (hi : s.kind i = .orthogonal) : Prop :=
  ∀ z : T.test i, z = 1 ∨ z = T.diagonalMinus hi

variable {E : Type w} [Field E] (A : Plane E)

theorem minus_ne_one : T.diagonalMinus hi ≠ 1 := by
  intro h
  obtain ⟨u⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have he : (-1 : ℂˣ) = 1 := congrArg (fun x : T.test i => x.val u) h
  have h' := congrArg Units.val he
  norm_num at h'

def localization (h : T.Signs hi) : T.test i →* A.torus where
  toFun z := if z = 1 then 1 else A.ratio A.axis
  map_one' := by simp
  map_mul' x y := by
    have hsq : A.ratio A.axis * A.ratio A.axis = 1 := by
      apply Subtype.ext
      rw [Subgroup.coe_mul, A.ratio_axis, Subgroup.coe_one]
      simp
    rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;>
      simp [T.minus_ne_one hi, ← sq, T.minus_sq, show A.ratio A.axis ^ 2 = 1 by rw [sq, hsq]]

@[simp] theorem localization_minus (h : T.Signs hi) :
    (T.localization hi A h (T.diagonalMinus hi)).val = -1 := by
  simp [localization, T.minus_ne_one hi]

variable [TopologicalSpace E] [IsTopologicalRing E] [ContinuousInv₀ E] [T1Space E] [NeZero (2 : E)]
  {A} (N : A.Norm (FiniteCompletion K v))

/-- Local correction on a norm-one torus. The character on the base is unramified. -/
def correction : A.torus →ₜ* ℂˣ :=
  N.twist (orderCharacter v (T.finitePart i (T.diagonalMinus hi)))
    (orderCharacter_square v (T.value_sq hi))

theorem correction_ratio (y : Eˣ) :
    T.correction hi N (A.ratio y) =
      orderCharacter v (T.finitePart i (T.diagonalMinus hi)) (N.map y) :=
  N.twist_ratio _ _ y

theorem correction_restrict (h : T.Signs hi)
    (ho : Odd ((topologicalData v).ord (N.map A.axis))) (z : T.test i) :
    T.correction hi N (T.localization hi A h z) = T.finitePart i z := by
  rcases h z with rfl | rfl
  · simp
  · unfold correction
    rw [N.twist_minus_one _ _ _ (T.localization_minus hi A h)]
    exact orderCharacter_odd v (T.value_sq hi) _ ho

end CentralTests

variable (v)

/-- Candidate standard coordinates for a base twist of the trivial torus character. -/
def planePair (a : ℂˣ) (η : Quasi v) : Fin 2 → Quasi v :=
  ![orderCharacter v a, orderCharacter v a * η]

theorem planePair_det {a : ℂˣ} (ha : a ^ 2 = 1) (η : Quasi v)
    (x : (FiniteCompletion K v)ˣ) : ∏ j, planePair v a η j x = η x := by
  rw [Fin.prod_univ_two]
  change orderCharacter v a x * (orderCharacter v a x * η x) = η x
  rw [← mul_assoc, ← sq, orderCharacter_square v ha, one_mul]

theorem planePair_unramified (a : ℂˣ) (η : Quasi v) (j : Fin 2) :
    Unramified (planePair v a η j) ↔ j = 0 ∨ Unramified η := by
  fin_cases j
  · exact iff_of_true (unramified_orderCharacter v a) (Or.inl rfl)
  · change Unramified (orderCharacter v a * η) ↔ (1 : Fin 2) = 0 ∨ Unramified η
    rw [or_iff_right one_ne_zero]
    unfold Unramified
    apply forall_congr'
    intro x
    change orderCharacter v a _ * η _ = 1 ↔ _
    rw [unramified_orderCharacter v a x, one_mul]

theorem planePair_sparse (a : ℂˣ) (η : Quasi v) :
    {j | ¬ Unramified (planePair v a η j)}.Subsingleton := by
  intro j hj k hk
  have hj' : j ≠ 0 := fun h => hj ((planePair_unramified v a η j).mpr (.inl h))
  have hk' : k ≠ 0 := fun h => hk ((planePair_unramified v a η k).mpr (.inl h))
  omega

/-- Distinct planes may use separate signs, provided the determinant characters
    have disjoint ramification. Count both coordinates of every plane. -/
theorem planePairs_sparse {I : Type*} (a : I → ℂˣ) (η : I → Quasi v)
    (h : {i | ¬ Unramified (η i)}.Subsingleton) :
    {p : I × Fin 2 | ¬ Unramified (planePair v (a p.1) (η p.1) p.2)}.Subsingleton := by
  rintro ⟨i, j⟩ hj ⟨k, l⟩ hl
  have e : i = k := h
    (fun hi => hj ((planePair_unramified v _ _ _).mpr (.inr hi)))
    (fun hk => hl ((planePair_unramified v _ _ _).mpr (.inr hk)))
  subst k
  exact congrArg (Prod.mk i) (planePair_sparse v (a i) (η i) hj hl)

/-- A split torus cannot provide a ramified correction by an inverse pair. -/
theorem unramified_of_split_sparse (χ : Quasi v)
    (h : {j : Fin 2 | ¬ Unramified (![χ, χ⁻¹] j)}.Subsingleton) : Unramified χ := by
  by_contra hn
  have hi : ¬ Unramified χ⁻¹ := by
    intro hu
    apply hn
    intro x
    exact inv_eq_one.mp (hu x)
  exact zero_ne_one (h (x := 0) (y := 1) hn hi)

end Langlands.Endoscopy.Real.ProductGlobalization
