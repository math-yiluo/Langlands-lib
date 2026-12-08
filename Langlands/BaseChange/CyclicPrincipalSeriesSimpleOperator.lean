import Langlands.BaseChange.CyclicPrincipalSeriesSimpleNumerator
import Langlands.BaseChange.CyclicPrincipalSeriesNormalizedSimple
import Langlands.Representation.Smooth.FixedVectors.Definitions

/-!
# The actual normalized simple intertwining operator

The regularized numerator intertwines right translation on the smooth
principal series. Its normalized operator restricts on Iwahori fixed
vectors to the rational simple operator in inverse Weyl coordinates.
-/

noncomputable section

open ValuativeRel MeasureTheory Langlands.GeneralLinear Langlands.Induction
open Langlands.Conductor.UnramifiedPrincipalSeries

universe u

namespace Langlands.BaseChange.CyclicPrincipalSeriesSimpleOperator

open CyclicPrincipalSeriesIntertwiningTail CyclicPrincipalSeriesSimpleNumerator
open CyclicPrincipalSeriesSphericalTruncation CyclicPrincipalSeriesIwahoriCoordinates
open CyclicPrincipalSeriesSimpleIntertwining CyclicPrincipalSeriesNormalizedSimple

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
  {m : ℕ} {ϖ : Fˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
  (hord : FML.ord F (ϖ : F) = 1)
  {q : ℕ} (hq : IsResidueCardinality (F := F) q) {z : Fin (m + 1) → ℂˣ}
  (μ : Measure F) [μ.IsAddHaarMeasure]

local notation "G" => GeneralLinear (m + 1) F
local notation "B" => upperTriangularSubgroup (m + 1) F
local notation "O" => (𝒪[F] : Set F)
local notation "Q" => (q : ℂ)
local notation "W" => Equiv.Perm (Fin (m + 1))

private theorem simpleNumerator_add {i j : Fin (m + 1)} (hij : j.val = i.val + 1)
    (f f' : PrincipalSeries hϖ m hq z) (g : G) :
    simpleNumerator hϖ hq μ (by omega : i ≠ j) (f + f') g =
      simpleNumerator hϖ hq μ (by omega : i ≠ j) f g +
        simpleNumerator hϖ hq μ (by omega : i ≠ j) f' g := by
  have hne : i ≠ j := by omega
  have hval (x : G) : value hϖ m (f + f') x = value hϖ m f x + value hϖ m f' x := rfl
  have hΔ : simpleCorrection hϖ hq hne (f + f') g =
      fun t => simpleCorrection hϖ hq hne f g t + simpleCorrection hϖ hq hne f' g t := by
    funext t
    simp only [simpleCorrection, hval]
    ring
  rw [simpleNumerator, simpleNumerator, simpleNumerator, hval, hΔ,
    integral_add (integrable_simpleCorrection hϖ hq μ hij f g)
      (integrable_simpleCorrection hϖ hq μ hij f' g)]
  ring

omit [BorelSpace F] [μ.IsAddHaarMeasure] in
private theorem simpleNumerator_smul {i j : Fin (m + 1)} (hne : i ≠ j)
    (c : ℂ) (f : PrincipalSeries hϖ m hq z) (g : G) :
    simpleNumerator hϖ hq μ hne (c • f) g = c * simpleNumerator hϖ hq μ hne f g := by
  have hval (x : G) : value hϖ m (c • f) x = c * value hϖ m f x := rfl
  have hΔ : simpleCorrection hϖ hq hne (c • f) g = fun t => c * simpleCorrection hϖ hq hne f g t := by
    funext t
    simp only [simpleCorrection, hval]
    ring
  rw [simpleNumerator, simpleNumerator, hval, hΔ, integral_const_mul]
  ring

private def normalization (q a : ℂ) : ℂ := q / (1 - q * a)

private def simpleOutput {i j : Fin (m + 1)} (hij : j.val = i.val + 1)
    (f : PrincipalSeries hϖ m hq z) : PrincipalSeries hϖ m hq (z ∘ Equiv.swap i j) := by
  let σ := Langlands.characterRepresentation (normalizedCharacter hϖ m hq z)
  let σ' := Langlands.characterRepresentation (normalizedCharacter hϖ m hq (z ∘ Equiv.swap i j))
  let K := Classical.choose f.property
  have hK := Classical.choose_spec f.property
  let d := normalization Q ((z i / z j : ℂˣ) : ℂ)
  have hne : i ≠ j := by omega
  refine smoothFunctionOf B σ' (fun g => d * simpleNumerator hϖ hq μ hne f g) ?_ K ?_
  · intro b g
    rw [simpleNumerator_covariant hϖ hq hord μ hij f b g]
    change _ = (normalizedCharacter hϖ m hq (z ∘ Equiv.swap i j) b : ℂ) *
      (d * simpleNumerator hϖ hq μ hne f g)
    ring
  · intro k g
    have hright (x : G) : value hϖ m f (x * k.val) = value hϖ m f x :=
      congrArg (fun v : EquivariantFunctions B σ => v.val x) (hK k)
    simp only [simpleNumerator, simpleCorrection, ← mul_assoc, hright]

private theorem value_simpleOutput {i j : Fin (m + 1)} (hij : j.val = i.val + 1)
    (f : PrincipalSeries hϖ m hq z) (g : G) :
    value hϖ m (simpleOutput hϖ hord hq μ hij f) g =
      normalization Q ((z i / z j : ℂˣ) : ℂ) *
        simpleNumerator hϖ hq μ (by omega : i ≠ j) f g := rfl

/-- The compactly regularized normalized simple map on actual smooth
principal-series functions. -/
def normalizedSimpleIntertwiner {i j : Fin (m + 1)} (hij : j.val = i.val + 1) :
    (principalSeries hϖ m hq z).IntertwiningMap (principalSeries hϖ m hq (z ∘ Equiv.swap i j)) where
  toLinearMap :=
    { toFun := simpleOutput hϖ hord hq μ hij
      map_add' f f' := by
        apply Subtype.ext
        apply Subtype.ext
        funext g
        change value hϖ m (simpleOutput hϖ hord hq μ hij (f + f')) g =
          value hϖ m (simpleOutput hϖ hord hq μ hij f) g + value hϖ m (simpleOutput hϖ hord hq μ hij f') g
        rw [value_simpleOutput, value_simpleOutput, value_simpleOutput, simpleNumerator_add hϖ hq μ hij,
          mul_add]
      map_smul' c f := by
        apply Subtype.ext
        apply Subtype.ext
        funext g
        change value hϖ m (simpleOutput hϖ hord hq μ hij (c • f)) g =
          c * value hϖ m (simpleOutput hϖ hord hq μ hij f) g
        rw [value_simpleOutput, value_simpleOutput, simpleNumerator_smul hϖ hq μ]
        ring }
  isIntertwining' k := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change value hϖ m (simpleOutput hϖ hord hq μ hij (principalSeries hϖ m hq z k f)) g =
      value hϖ m (simpleOutput hϖ hord hq μ hij f) (g * k)
    simp only [value_simpleOutput, simpleNumerator, simpleCorrection, rightTranslation, mul_assoc]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] in
include hϖ in
private theorem mem_rootBall_neg_one (t : F) :
    t ∈ rootBall ϖ (-1) ↔ valuation F t < 1 := by
  have hv := Iwasawa.valuation_pos (valuation F) ϖ
  change valuation F t ≤ valuation F (ϖ : F) ^ (-(-1 : ℤ)) ↔ valuation F t < 1
  by_cases ht : t = 0
  · simp [ht, zero_lt_one, zero_le]
  obtain ⟨e, he⟩ := hϖ.2 t ht
  rw [he, zpow_le_zpow_iff_right_of_lt_one₀ hv hϖ.1,
    zpow_lt_one_iff_right_of_lt_one₀ hv hϖ.1]
  omega

variable {π : 𝒪[F]} (hπ : Irreducible π)

local notation "I" => rotationParahoric hπ (BlockShape.singletons (m + 1))
local notation "P" => GeneralLinear.permutation (m + 1) F

include hord in
private theorem integral_simpleCorrection_permutation {i j : Fin (m + 1)} (hij : j.val = i.val + 1)
    (f : fixedVectors (principalSeries hϖ m hq z) (I).toSubgroup) (w : W) :
    let x := normalizedEvaluateEquiv hπ hϖ hq z f
    (∫ t, simpleCorrection hϖ hq (by omega : i ≠ j) f.val (P w⁻¹) t ∂μ) =
      (μ.real O : ℂ) * (if w i < w j then 1 else Q⁻¹) * (x (w * Equiv.swap i j) - x w) := by
  let x := normalizedEvaluateEquiv hπ hϖ hq z f
  let r : ℤ := if w i < w j then 0 else -1
  let S := rootBall ϖ r
  let c := x (w * Equiv.swap i j) - x w
  have hs (t : F) : t ∈ S ↔ valuation F t < 1 ∨ (w i < w j ∧ valuation F t ≤ 1) := by
    by_cases hw : w i < w j
    · simp only [S, r, ite_eq_left hw, rootBall_zero, hw, true_and]
      exact ⟨Or.inr, fun h => h.elim le_of_lt id⟩
    · simp [S, r, hw, mem_rootBall_neg_one hϖ]
  have hΔ : simpleCorrection hϖ hq (by omega : i ≠ j) f.val (P w⁻¹) = S.indicator (fun _ => c) := by
    funext t
    have ht := simpleIntegrand hπ hϖ hq z hij f w t
    change value hϖ m f.val (simpleRootPoint (by omega : i ≠ j) t * P w⁻¹) =
      x w * value hϖ m (sphericalSection hϖ m hq z) (simpleRootPoint (by omega : i ≠ j) t) +
        (if valuation F t < 1 ∨ (w i < w j ∧ valuation F t ≤ 1) then c else 0) at ht
    change value hϖ m f.val (simpleRootPoint (by omega : i ≠ j) t * P w⁻¹) -
        x w * value hϖ m (sphericalSection hϖ m hq z) (simpleRootPoint (by omega : i ≠ j) t) = _
    rw [ht, add_sub_cancel_left]
    by_cases hm : t ∈ S
    · rw [ite_eq_left ((hs t).mp hm), Set.indicator_of_mem hm]
    · rw [ite_eq_right (mt (hs t).mpr hm), Set.indicator_of_notMem hm]
  rw [hΔ, integral_indicator (isOpen_rootBall r).measurableSet,
    integral_const, measureReal_restrict_apply_univ, Complex.real_smul,
    measureReal_rootBall_zpow hϖ hq hord μ]
  change Q ^ r * (μ.real O : ℂ) * c = (μ.real O : ℂ) * (if w i < w j then 1 else Q⁻¹) * c
  rw [mul_comm (Q ^ r)]
  by_cases hw : w i < w j <;> simp [r, hw]

/-- Under additive Haar mass one on the integer ring, the actual
intertwiner has precisely the rational simple coordinate operator. -/
theorem normalizedEvaluateEquiv_normalizedSimpleIntertwiner
    {i j : Fin (m + 1)} (hij : j.val = i.val + 1) (hmass : μ.real O = 1)
    (hden : 1 - Q * ((z i / z j : ℂˣ) : ℂ) ≠ 0)
    (f : fixedVectors (principalSeries hϖ m hq z) (I).toSubgroup) :
    normalizedEvaluateEquiv hπ hϖ hq (z ∘ Equiv.swap i j)
        (fixedVectorsMap (normalizedSimpleIntertwiner hϖ hord hq μ hij) (I).toSubgroup f) =
      normalizedSimple Q ((z i / z j : ℂˣ) : ℂ) i j (normalizedEvaluateEquiv hπ hϖ hq z f) := by
  funext w
  let x := normalizedEvaluateEquiv hπ hϖ hq z f
  let a : ℂ := (z i / z j : ℂˣ)
  change value hϖ m (simpleOutput hϖ hord hq μ hij f.val) (P w⁻¹) =
    normalizedSimple Q a i j x w
  rw [value_simpleOutput, simpleNumerator, integral_simpleCorrection_permutation hϖ hord hq μ hπ hij f w,
    normalizedSimple_apply, rightSimple_apply, hmass, Complex.ofReal_one]
  change Q / (1 - Q * a) * (1 * (1 - Q⁻¹ * a) * x w +
    (1 - a) * (1 * (if w i < w j then 1 else Q⁻¹) * (x (w * Equiv.swap i j) - x w))) = _
  apply (eq_div_iff hden).mpr
  rw [mul_right_comm (Q / (1 - Q * a)), div_mul_cancel₀ _ hden]
  have hQ : Q ≠ 0 := Nat.cast_ne_zero.mpr (residueCardinality_pos hq).ne'
  by_cases hw : w i < w j <;> simp only [hw, ite_true, ite_false] <;> field_simp [hQ] <;> ring

end Langlands.BaseChange.CyclicPrincipalSeriesSimpleOperator

namespace Langlands.BaseChange

open CyclicPrincipalSeriesSimpleOperator CyclicPrincipalSeriesIwahoriCoordinates
open CyclicPrincipalSeriesNormalizedSimple

/-- The rational simple operator on Iwahori coordinates is the action of
an actual normalized intertwiner of the induced representations. -/
def CyclicPrincipalSeriesSimpleOperatorStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace F] [BorelSpace F] (m : ℕ) {π : 𝒪[F]} (hπ : Irreducible π)
    {ϖ : Fˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ) (hord : FML.ord F (ϖ : F) = 1)
    {q : ℕ} (hq : IsResidueCardinality (F := F) q) (z : Fin (m + 1) → ℂˣ)
    (μ : Measure F) [μ.IsAddHaarMeasure] (_hmass : μ.real (𝒪[F] : Set F) = 1)
    (i j : Fin (m + 1)) (hij : j.val = i.val + 1)
    (_hden : 1 - (q : ℂ) * ((z i / z j : ℂˣ) : ℂ) ≠ 0),
    let I := (rotationParahoric hπ (BlockShape.singletons (m + 1))).toSubgroup
    ∀ f : fixedVectors (principalSeries hϖ m hq z) I,
      normalizedEvaluateEquiv hπ hϖ hq (z ∘ Equiv.swap i j)
          (fixedVectorsMap (normalizedSimpleIntertwiner hϖ hord hq μ hij) I f) =
        normalizedSimple (q : ℂ) ((z i / z j : ℂˣ) : ℂ) i j (normalizedEvaluateEquiv hπ hϖ hq z f)

theorem cyclicPrincipalSeriesSimpleOperator : CyclicPrincipalSeriesSimpleOperatorStatement.{u} := by
  intro F _ _ _ _ _ _ m π hπ ϖ hϖ hord q hq z μ _ hmass i j hij hden I f
  exact normalizedEvaluateEquiv_normalizedSimpleIntertwiner hϖ hord hq μ hπ hij hmass hden f

end Langlands.BaseChange
