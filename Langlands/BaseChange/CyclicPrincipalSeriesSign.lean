import Langlands.BaseChange.CyclicIwahoriSimpleAction
import Langlands.Representation.Classification.SegmentFullJacquetCentral

/-!
# The finite Hecke sign line in principal-series coordinates

The simple Hecke eigenvalue `-1` determines the Weyl coordinates from their
value at the identity. The normalized coordinates are the powers of `(-q)⁻¹`
given by the inversion counts.
-/

noncomputable section

open ValuativeRel MeasureTheory Langlands.GeneralLinear Langlands.Induction
open Langlands.BushnellKutzko.SplitTypeJacquet Langlands.Hecke

namespace Langlands.BaseChange.CyclicPrincipalSeriesSign

open CyclicIwahoriSimpleAction CyclicPrincipalSeriesIwahoriCoordinates

universe u

variable {n : ℕ}

/-- Inverse Weyl coordinates of the finite sign vector with identity value one. -/
def signCoordinates (q : ℂ) (w : Equiv.Perm (Fin n)) : ℂ :=
  (-q)⁻¹ ^ permutationInversionCount n w

@[simp]
theorem signCoordinates_one (q : ℂ) : signCoordinates q (1 : Equiv.Perm (Fin n)) = 1 := by
  rw [signCoordinates, permutationInversionCount_one, pow_zero]

private theorem inversionCount_leftSwap_of_descent {w : Equiv.Perm (Fin n)} {i j : Fin n}
    (hij : j.val = i.val + 1) (hw : w⁻¹ j < w⁻¹ i) :
    permutationInversionCount n (Equiv.swap i j * w) + 1 = permutationInversionCount n w := by
  rw [← permutationInversionCount_inv (Equiv.swap i j * w), mul_inv_rev, Equiv.swap_inv,
    ← simpleReflection, permutationInversionCount_mul_simpleReflection hij.symm hw,
    permutationInversionCount_inv]

private theorem signCoordinates_descent (q : ℂ) (hq : q ≠ 0)
    {w : Equiv.Perm (Fin n)} {i j : Fin n} (hij : j.val = i.val + 1) (hw : w⁻¹ j < w⁻¹ i) :
    signCoordinates q (Equiv.swap i j * w) = -q * signCoordinates q w := by
  unfold signCoordinates
  rw [← inversionCount_leftSwap_of_descent hij hw, pow_succ]
  rw [mul_left_comm, mul_inv_cancel₀ (neg_ne_zero.mpr hq), mul_one]

private theorem signCoordinates_ascent (q : ℂ) (hq : q ≠ 0)
    {w : Equiv.Perm (Fin n)} {i j : Fin n} (hij : j.val = i.val + 1) (hw : w⁻¹ i < w⁻¹ j) :
    q * signCoordinates q (Equiv.swap i j * w) = -signCoordinates q w := by
  let s := Equiv.swap i j
  have hw' : (s * w)⁻¹ j < (s * w)⁻¹ i := by
    simpa only [s, mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply,
      Equiv.swap_apply_right, Equiv.swap_apply_left] using hw
  have hh := signCoordinates_descent q hq hij hw'
  have hssw : s * (s * w) = w := by simp only [← mul_assoc, s, Equiv.swap_mul_self, one_mul]
  change signCoordinates q (s * (s * w)) = -q * signCoordinates q (s * w) at hh
  rw [hssw, neg_mul] at hh
  rw [hh, neg_neg]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {π : 𝒪[F]} (hπ : Irreducible π)
  [MeasurableSpace (GeneralLinear (m + 1) F)] [BorelSpace (GeneralLinear (m + 1) F)]
  (μ : Measure (GeneralLinear (m + 1) F)) [μ.IsHaarMeasure]

local notation "B" => upperTriangularSubgroup (m + 1) F
local notation "W" => Equiv.Perm (Fin (m + 1))
local notation "I" => rotationParahoric hπ (BlockShape.singletons (m + 1))
local notation "hI" => isCompact_rotationParahoric hπ (BlockShape.singletons (m + 1))
local notation "qF" =>
  ((Nat.card (IsLocalRing.ResidueField (Valuation.integer (valuation F))) : ℕ) : ℂ)
local notation "σ[" χ "]" => characterRepresentation (R := ℂ) χ
local notation "ρ[" χ "]" => smoothInduced B (characterRepresentation (R := ℂ) χ)
local notation "V[" χ "]" => fixedVectors (ρ[χ]) (OpenSubgroup.toSubgroup I)

/-- The common sign eigencondition for the actual simple double-coset operators. -/
def IsSignVector (χ : B →* ℂˣ) (f : V[χ]) : Prop :=
  ∀ (i j : Fin (m + 1)), j.val = i.val + 1 →
    doubleCosetOperator I hI μ (ρ[χ]) (smoothInduced_smooth B (σ[χ]))
      (GeneralLinear.permutation (m + 1) F (Equiv.swap i j)) f = -f

/-- The simple sign eigencondition is equivalent to the Weyl coordinate formula. -/
theorem isSignVector_iff_coordinates (χ : B →* ℂˣ)
    (hχ : ∀ b : B, b.val ∈ Kint F m → χ b = 1) (f : V[χ]) :
    IsSignVector hπ μ χ f ↔
      ∀ w : W, evaluate hπ χ f w = evaluate hπ χ f 1 * signCoordinates qF w := by
  let x := evaluate hπ χ f
  have hq : qF ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  constructor
  · intro hf w
    change x w = x 1 * signCoordinates qF w
    induction w using (measure (permutationInversionCount (m + 1))).wf.induction with
    | h w ih =>
      by_cases hw : w = 1
      · subst w
        rw [signCoordinates_one, mul_one]
      obtain ⟨k, hk, hdesc⟩ := SegmentFullJacquet.exists_descent_of_ne_one (inv_ne_one.mpr hw)
      let i : Fin (m + 1) := ⟨k, by omega⟩
      let j : Fin (m + 1) := ⟨k + 1, hk⟩
      let s := Equiv.swap i j
      have hij : j.val = i.val + 1 := rfl
      have hdesc' : w⁻¹ j < w⁻¹ i := hdesc
      have hlt : permutationInversionCount (m + 1) (s * w) <
          permutationInversionCount (m + 1) w := by
        have h := inversionCount_leftSwap_of_descent hij hdesc'
        change permutationInversionCount (m + 1) (s * w) + 1 = _ at h
        omega
      have hrec : x (s * w) + (qF - 1) * x w = -x w := by
        have h := evaluate_simpleDoubleCoset hπ μ hij χ hχ f w
        dsimp only at h
        rw [hf i j hij, map_neg, Pi.neg_apply, ite_eq_right hdesc'.not_gt] at h
        exact h.symm
      have hrec' : x (s * w) = -qF * x w := by linear_combination hrec
      apply mul_left_cancel₀ (neg_ne_zero.mpr hq)
      calc
        _ = x (s * w) := hrec'.symm
        _ = x 1 * signCoordinates qF (s * w) := ih (s * w) hlt
        _ = _ := by
          rw [show signCoordinates qF (s * w) = -qF * signCoordinates qF w
            from signCoordinates_descent qF hq hij hdesc', mul_left_comm]
  · intro hx i j hij
    apply (evaluate_bijective hπ χ hχ).injective
    funext w
    rw [evaluate_simpleDoubleCoset hπ μ hij χ hχ, map_neg, Pi.neg_apply]
    rw [hx w, hx (Equiv.swap i j * w)]
    by_cases hw : w⁻¹ i < w⁻¹ j
    · rw [ite_eq_left hw, mul_left_comm, signCoordinates_ascent qF hq hij hw, mul_neg]
    · have hlt : i < j := by omega
      have hw' : w⁻¹ j < w⁻¹ i :=
        lt_of_le_of_ne (le_of_not_gt hw) ((w⁻¹ : W).injective.ne hlt.ne.symm)
      rw [ite_eq_right hw, signCoordinates_descent qF hq hij hw']
      ring

omit [MeasurableSpace (GeneralLinear (m + 1) F)] [BorelSpace (GeneralLinear (m + 1) F)]
  [μ.IsHaarMeasure] in
/-- The vector with sign coordinates, normalized by evaluation at the identity. -/
def signVector (χ : B →* ℂˣ) (hχ : ∀ b : B, b.val ∈ Kint F m → χ b = 1) : V[χ] :=
  (evaluateEquiv hπ χ hχ).symm (signCoordinates qF)

omit [MeasurableSpace (GeneralLinear (m + 1) F)] [BorelSpace (GeneralLinear (m + 1) F)]
  [μ.IsHaarMeasure] in
@[simp]
theorem evaluate_signVector (χ : B →* ℂˣ) (hχ : ∀ b : B, b.val ∈ Kint F m → χ b = 1) :
    evaluate hπ χ (signVector hπ χ hχ) = signCoordinates qF :=
  (evaluateEquiv hπ χ hχ).apply_symm_apply _

theorem isSignVector_signVector (χ : B →* ℂˣ)
    (hχ : ∀ b : B, b.val ∈ Kint F m → χ b = 1) :
    IsSignVector hπ μ χ (signVector hπ χ hχ) := by
  rw [isSignVector_iff_coordinates hπ μ χ hχ, evaluate_signVector]
  simp

/-- The sign eigencondition has exactly one solution with identity value one. -/
theorem existsUnique_signVector (χ : B →* ℂˣ)
    (hχ : ∀ b : B, b.val ∈ Kint F m → χ b = 1) :
    ∃! f : V[χ], IsSignVector hπ μ χ f ∧ evaluate hπ χ f 1 = 1 := by
  refine ⟨signVector hπ χ hχ, ⟨isSignVector_signVector hπ μ χ hχ, by simp⟩, ?_⟩
  intro f hf
  apply (evaluate_bijective hπ χ hχ).injective
  funext w
  rw [evaluate_signVector, (isSignVector_iff_coordinates hπ μ χ hχ f).mp hf.1 w, hf.2, one_mul]

end Langlands.BaseChange.CyclicPrincipalSeriesSign

namespace Langlands.BaseChange

open CyclicPrincipalSeriesSign CyclicPrincipalSeriesIwahoriCoordinates

universe u

/-- In the Iwahori-fixed principal series the finite sign eigencondition has a
unique vector with identity evaluation one. -/
def CyclicPrincipalSeriesSignStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ) {π : 𝒪[F]} (hπ : Irreducible π),
    let G := GeneralLinear (m + 1) F
    ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
      (χ : upperTriangularSubgroup (m + 1) F →* ℂˣ),
    (∀ b : upperTriangularSubgroup (m + 1) F, b.val ∈ Kint F m → χ b = 1) →
    let I := rotationParahoric hπ (BlockShape.singletons (m + 1))
    let ρ := smoothInduced (upperTriangularSubgroup (m + 1) F) (characterRepresentation χ)
    ∃! f : fixedVectors ρ I.toSubgroup, IsSignVector hπ μ χ f ∧ evaluate hπ χ f 1 = 1

theorem cyclicPrincipalSeriesSign : CyclicPrincipalSeriesSignStatement := by
  intro F _ _ _ _ m π hπ G _ _ μ _ χ hχ
  exact existsUnique_signVector hπ μ χ hχ

end Langlands.BaseChange
