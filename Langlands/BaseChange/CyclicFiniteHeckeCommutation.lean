import Langlands.BaseChange.CyclicPrincipalSeriesNormalizedSimple

/-!
# The left and right finite Hecke actions in inverse Weyl coordinates

The left simple Hecke operators commute with the right simple operators,
and hence with the rational simple intertwining operators.
-/

noncomputable section

open ValuativeRel MeasureTheory Langlands.GeneralLinear Langlands.Induction Langlands.Hecke
open Langlands.BushnellKutzko.SplitTypeJacquet

namespace Langlands.BaseChange.CyclicFiniteHeckeCommutation

open CyclicPrincipalSeriesNormalizedSimple CyclicIwahoriSimpleAction
open CyclicPrincipalSeriesIwahoriCoordinates

universe u

variable {n : ℕ}

local notation "W" => Equiv.Perm (Fin n)

/-- Inverting the Weyl argument exchanges the left and right formulas. -/
def invertCoordinates : Module.End ℂ (W → ℂ) where
  toFun x w := x w⁻¹
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The left simple formula, acting on the Weyl evaluation of the principal series. -/
def leftSimple (q : ℂ) (i j : Fin n) : Module.End ℂ (W → ℂ) :=
  invertCoordinates * rightSimple q i j * invertCoordinates

theorem leftSimple_apply (q : ℂ) (i j : Fin n) (x : W → ℂ) (w : W) :
    leftSimple q i j x w = if w⁻¹ i < w⁻¹ j then q * x (Equiv.swap i j * w)
      else x (Equiv.swap i j * w) + (q - 1) * x w := by
  change rightSimple q i j (fun v => x v⁻¹) w⁻¹ = _
  rw [rightSimple_apply, mul_inv_rev, Equiv.swap_inv, inv_inv]

private theorem swap_lt_swap_iff {k l a b : Fin n} (hkl : l.val = k.val + 1)
    (hne : ¬ ((a = k ∧ b = l) ∨ (a = l ∧ b = k))) :
    Equiv.swap k l a < Equiv.swap k l b ↔ a < b := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

private theorem mul_swap (w : W) (k l : Fin n) :
    w * Equiv.swap k l = Equiv.swap (w k) (w l) * w := by
  have h : w * Equiv.swap k l * w⁻¹ = Equiv.swap (w k) (w l) :=
    Equiv.symm_trans_swap_trans k l w
  rw [← h, mul_assoc (w * Equiv.swap k l), inv_mul_cancel, mul_one]

/-- Left and right simple Hecke operators commute. -/
theorem leftSimple_mul_rightSimple (q : ℂ) {i j k l : Fin n}
    (hij : j.val = i.val + 1) (hkl : l.val = k.val + 1) :
    leftSimple q i j * rightSimple q k l = rightSimple q k l * leftSimple q i j := by
  let s := Equiv.swap i j
  let t := Equiv.swap k l
  let L := leftSimple q i j
  let R := rightSimple q k l
  have hlt : i < j := by omega
  have hrt : k < l := by omega
  apply LinearMap.ext
  intro x
  funext w
  change L (R x) w = R (L x) w
  by_cases h : (w k = i ∧ w l = j) ∨ (w k = j ∧ w l = i)
  · have hst : s * w = w * t := by
      change Equiv.swap i j * w = w * Equiv.swap k l
      rw [mul_swap]
      rcases h with ⟨hk, hl⟩ | ⟨hk, hl⟩
      · rw [hk, hl]
      · rw [hk, hl, Equiv.swap_comm]
    have hst' : s * (w * t) = (w * t) * t := by rw [← mul_assoc, hst]
    have hW : w⁻¹ i < w⁻¹ j ↔ w k < w l := by
      rcases h with ⟨hk, hl⟩ | ⟨hk, hl⟩
      · rw [← hk, ← hl]
        simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
        rw [hk, hl]
        exact iff_of_true hrt hlt
      · rw [← hk, ← hl]
        simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
        rw [hk, hl]
        exact iff_of_false hrt.not_gt hlt.not_gt
    have hW' : (w * t)⁻¹ i < (w * t)⁻¹ j ↔ (w * t) k < (w * t) l := by
      calc
        _ ↔ w⁻¹ j < w⁻¹ i := by
          rw [← hst, mul_inv_rev, show s⁻¹ = s from Equiv.swap_inv _ _]
          simp only [s, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        _ ↔ w l < w k := by
          rcases h with ⟨hk, hl⟩ | ⟨hk, hl⟩
          · rw [← hk, ← hl]
            simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
            rw [hk, hl]
            exact iff_of_false hrt.not_gt hlt.not_gt
          · rw [← hk, ← hl]
            simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
            rw [hk, hl]
            exact iff_of_true hrt hlt
        _ ↔ _ := by simp only [t, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    have hw (y : W → ℂ) : L y w = R y w := by
      change leftSimple q i j y w = rightSimple q k l y w
      simp only [leftSimple_apply, rightSimple_apply, hW,
        show Equiv.swap i j * w = w * Equiv.swap k l from hst]
    have hw' (y : W → ℂ) : L y (w * t) = R y (w * t) := by
      change leftSimple q i j y (w * t) = rightSimple q k l y (w * t)
      simp only [leftSimple_apply, rightSimple_apply, hW',
        show Equiv.swap i j * (w * t) = (w * t) * Equiv.swap k l from hst']
    have hRw (y : W → ℂ) : R y w =
        if w k < w l then q * y (w * t) else y (w * t) + (q - 1) * y w :=
      rightSimple_apply q k l y w
    rw [hw (R x), hRw (R x), hRw (L x), hw' x, hw x]
  · have hR : (Equiv.swap i j * w) k < (Equiv.swap i j * w) l ↔ w k < w l :=
      swap_lt_swap_iff hij h
    have hne : ¬ ((w⁻¹ i = k ∧ w⁻¹ j = l) ∨ (w⁻¹ i = l ∧ w⁻¹ j = k)) := by
      intro he
      apply h
      rcases he with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact Or.inl ⟨by rw [← hi]; exact w.apply_symm_apply _,
          by rw [← hj]; exact w.apply_symm_apply _⟩
      · exact Or.inr ⟨by rw [← hj]; exact w.apply_symm_apply _,
          by rw [← hi]; exact w.apply_symm_apply _⟩
    have hL : (w * Equiv.swap k l)⁻¹ i < (w * Equiv.swap k l)⁻¹ j ↔ w⁻¹ i < w⁻¹ j := by
      rw [mul_inv_rev, Equiv.swap_inv]
      exact swap_lt_swap_iff hkl hne
    change leftSimple q i j (rightSimple q k l x) w = rightSimple q k l (leftSimple q i j x) w
    simp only [leftSimple_apply, rightSimple_apply, hR, hL, mul_assoc (Equiv.swap i j) w (Equiv.swap k l)]
    split_ifs <;> ring

/-- The rational simple intertwiner commutes with the finite left simple action. -/
theorem leftSimple_mul_normalizedSimple (q a : ℂ) {i j k l : Fin n}
    (hij : j.val = i.val + 1) (hkl : l.val = k.val + 1) :
    leftSimple q i j * normalizedSimple q a k l = normalizedSimple q a k l * leftSimple q i j := by
  apply LinearMap.ext
  intro x
  simp only [Module.End.mul_apply, normalizedSimple, LinearMap.smul_apply, LinearMap.add_apply,
    map_smul, map_add, Module.End.one_apply]
  rw [show leftSimple q i j (rightSimple q k l x) = rightSimple q k l (leftSimple q i j x) from
    LinearMap.congr_fun (leftSimple_mul_rightSimple q hij hkl) x]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {π : 𝒪[F]} (hπ : Irreducible π)
  [MeasurableSpace (GeneralLinear (m + 1) F)] [BorelSpace (GeneralLinear (m + 1) F)]
  (μ : Measure (GeneralLinear (m + 1) F)) [μ.IsHaarMeasure]

local notation "B" => upperTriangularSubgroup (m + 1) F
local notation "ιShape" => BlockShape.singletons (m + 1)
local notation "I" => rotationParahoric hπ ιShape

/-- The left simple coordinate operator represents the actual normalized
simple double-coset operator in the principal series. -/
theorem leftSimple_eq_evaluate_doubleCoset {i j : Fin (m + 1)} (hij : j.val = i.val + 1)
    (χ : B →* ℂˣ) (hχ : ∀ b : B, b.val ∈ Kint F m → χ b = 1)
    (f : fixedVectors (smoothInduced B (characterRepresentation χ)) (I).toSubgroup) :
    leftSimple (Nat.card 𝓀[F] : ℂ) i j (evaluate hπ χ f) =
      evaluate hπ χ (doubleCosetOperator I (isCompact_rotationParahoric hπ ιShape) μ
        (smoothInduced B (characterRepresentation χ)) (smoothInduced_smooth B (characterRepresentation χ))
        (GeneralLinear.permutation (m + 1) F (Equiv.swap i j)) f) := by
  funext w
  rw [leftSimple_apply, evaluate_simpleDoubleCoset hπ μ hij χ hχ f w]

end Langlands.BaseChange.CyclicFiniteHeckeCommutation

namespace Langlands.BaseChange

open CyclicPrincipalSeriesNormalizedSimple CyclicFiniteHeckeCommutation

/-- Left finite simple operators commute with the rational simple
intertwiners in inverse Weyl coordinates. -/
def CyclicFiniteHeckeCommutationStatement : Prop :=
  ∀ (n : ℕ) (q a : ℂ) {i j k l : Fin n}, j.val = i.val + 1 → l.val = k.val + 1 →
    leftSimple q i j * normalizedSimple q a k l = normalizedSimple q a k l * leftSimple q i j

theorem cyclicFiniteHeckeCommutation : CyclicFiniteHeckeCommutationStatement :=
  fun _ q a _ _ _ _ hij hkl => leftSimple_mul_normalizedSimple q a hij hkl

end Langlands.BaseChange
