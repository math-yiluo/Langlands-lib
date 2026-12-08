import Langlands.BaseChange.InducedRotationCosetTrace
import Langlands.BaseChange.RotationTraceTableCount
import Langlands.BaseChange.SteinbergRotationCosetTwist
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Induced Steinberg traces on rotation cosets

The ordinary trace in Waldspurger V.11(1) is the trace of the normalized
induction of the equal-rank Steinberg representations twisted by successive
powers of an unramified determinant character. The table formula makes this
trace zero unless the shape before scaling and repetition consists of singletons.
In that case the product of the block weights gives the sign in V.11(1).
-/

noncomputable section

open MeasureTheory ValuativeRel

namespace Langlands.BaseChange

open GeneralLinear HarmonicAnalysis JacquetLanglands BushnellKutzko
  CuspidalSupport.LeviAdmissibility InducedRotationCosetTrace
  RepeatedBlockShape RotationCosetTables

universe u v

set_option allowUnsafeReducibility true in
attribute [local reducible] scaleShape repeatShape oneBlock

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

private theorem prod_primitiveRoot_powers {r : ℕ} (hr : 0 < r)
    {z : ℂ} (hz : IsPrimitiveRoot z r) :
    (∏ j : Fin r, z ^ j.val) = (-1 : ℂ) ^ (r - 1) := by
  rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i : ℕ => i),
    Finset.sum_range_id]
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' r
  · have ht2 : t * 2 = r := by omega
    have hsquare : (z ^ t) ^ 2 = 1 := by rw [← pow_mul, ht2, hz.pow_eq_one]
    have hhalf : z ^ t = -1 :=
      (sq_eq_one_iff.mp hsquare).resolve_left (hz.pow_ne_one_of_pos_of_lt (by omega) (by omega))
    have hexponent : r * (r - 1) / 2 = t * (r - 1) := by
      rw [← ht2, Nat.mul_right_comm, Nat.mul_div_cancel _ Nat.zero_lt_two]
    rw [hexponent, pow_mul, hhalf]
  · have hminus : r - 1 = t * 2 := by omega
    rw [hminus, ← Nat.mul_assoc, Nat.mul_div_cancel _ Nat.zero_lt_two, pow_mul,
      hz.pow_eq_one, one_pow, pow_mul', neg_one_sq, one_pow]

private theorem steinbergWeights_prod {r m : ℕ} (hr : 0 < r) (hm : 0 < m)
    {z : ℂ} (hz : IsPrimitiveRoot z r) (k : ℤ) :
    (∏ j : Fin r, (z ^ j.val) ^ k * (-1 : ℂ) ^ (((m - 1 : ℕ) : ℤ) * k)) =
      (-1 : ℂ) ^ (((r * m : ℕ) : ℤ) * k - k) := by
  rw [Finset.prod_mul_distrib, Finset.prod_zpow, prod_primitiveRoot_powers hr hz,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← zpow_natCast (-1 : ℂ) (r - 1), ← zpow_mul,
    ← zpow_natCast _ r, ← zpow_mul, ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
  have hr' : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  have hm' : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  congr 1
  rw [hr', hm', Nat.cast_mul]
  ring

open Classical in
/-- The ordinary induced trace for the shape `(r α)^e` in the proof of V.11(1).
Each inducing block has rank `e * s` and uses the same Steinberg representation.
The Haar measures on the blocks and the ambient group give the respective
standard maximal compact subgroups volume one. If the uniformizer value of
the unramified character is a primitive `r`-th root of unity, the trace is
`(-1)^(r * (e * s) * (d * s) - d * s)` for the singleton shape `α` and zero otherwise. -/
def InducedSteinbergRotationTraceStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData)
    {e r s n : ℕ} (he : 0 < e) (hr : 0 < r) (hs : 0 < s) (hN : e * (r * s) = n + 1),
    letI := T.topology
    letI := T.valuativeRel
    haveI := T.localField
    letI : ∀ N, MeasurableSpace (GeneralLinear N F.Carrier) := fun _ => borel _
    haveI : ∀ N, BorelSpace (GeneralLinear N F.Carrier) := fun _ => ⟨rfl⟩
    ∃ (St : SmoothRep.{0, u, max u v} ℂ (GeneralLinear (e * s) F.Carrier))
      (hSt : IsSquareIntegrable St.representation),
      St.representation.IsIrreducible ∧
      (∀ g, IsRegularElliptic g →
        HasCharacterValue St.representation hSt.isAdmissible g ((-1 : ℂ) ^ (e * s - 1))) ∧
      ∀ (ϖ : 𝒪[F.Carrier]) (hϖ : Irreducible ϖ) (χ : F.Carrierˣ →* ℂˣ),
        (∀ a : F.Carrierˣ, valuation F.Carrier (a : F.Carrier) = 1 → χ a = 1) →
        IsPrimitiveRoot
          (χ (Units.mk0 (ϖ : F.Carrier) (coe_uniformizer_ne_zero hϖ)) : ℂ) r →
        let μ := repeatShape (oneBlock s hs) r (r * s) rfl
        let B := scaleShape μ e (n + 1) hN he
        let π := fun j : Fin μ.length => twist ((χ ^ j.val).comp determinant) St.representation
        ∃ hπ : ∀ j, IsAdmissible (π j),
          ∀ (μi : ∀ j : Fin μ.length, Measure (GeneralLinear (e * μ.size j) F.Carrier))
            [∀ j, (μi j).IsHaarMeasure],
            (∀ j, μi j (standardMaximalCompact F.Carrier (e * μ.size j)) = 1) →
          ∀ (μG : Measure (GeneralLinear (n + 1) F.Carrier)) [μG.IsHaarMeasure],
            μG (standardMaximalCompact F.Carrier (n + 1)) = 1 →
          ∀ (α : BlockShape s) (d : ℤ), IsCoprime d (e : ℤ) →
            Character.distribution μG
              ((LocalFieldData.ofInstances F.Carrier).normalizedProductInduced B π)
              (isAdmissible_normalizedProductInduced B π hπ)
              (rotationCosetTest hϖ (repeatShape (scaleShape α r (r * s) rfl hr) e (n + 1) hN)
                (d * (r * s : ℕ))) =
            if α = BlockShape.singletons s then
              (-1 : ℂ) ^ (((r * (e * s) : ℕ) : ℤ) * (d * s) - d * s)
            else 0

theorem inducedSteinbergRotationTrace : InducedSteinbergRotationTraceStatement.{u, v} := by
  classical
  intro p _ F T e r s n he hr hs hN
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let : ∀ N, MeasurableSpace (GeneralLinear N F.Carrier) := fun _ => borel _
  have : ∀ N, BorelSpace (GeneralLinear N F.Carrier) := fun _ => ⟨rfl⟩
  obtain ⟨St, hSt, hirr, hchar, htrace⟩ :=
    steinbergRotationCosetTwist.{u, v} p F T (e * s) (Nat.mul_pos he hs)
  refine ⟨St, hSt, hirr, hchar, ?_⟩
  intro ϖ hϖ χ hχ hz
  let μ := repeatShape (oneBlock s hs) r (r * s) rfl
  let B := scaleShape μ e (n + 1) hN he
  let π := fun j : Fin μ.length => twist ((χ ^ j.val).comp determinant) St.representation
  have hf (j : Fin μ.length) :
      ∀ a : F.Carrierˣ, valuation F.Carrier (a : F.Carrier) = 1 → (χ ^ j.val) a = 1 := by
    intro a ha
    simp [hχ a ha]
  choose hπ hblock using fun j : Fin μ.length => htrace ϖ hϖ (χ ^ j.val) (hf j)
  refine ⟨hπ, ?_⟩
  intro μi _ hμi μG _ hμG α d hde
  let A := scaleShape α r (r * s) rfl hr
  let C := repeatShape A e (n + 1) hN
  let f := rotationCosetTest hϖ C (d * (r * s : ℕ))
  let a := Units.mk0 (ϖ : F.Carrier) (coe_uniformizer_ne_zero hϖ)
  let w (j : Fin μ.length) : ℂ :=
    ((χ ^ j.val) a : ℂ) ^ (d * s) * (-1 : ℂ) ^ (((e * s - 1 : ℕ) : ℤ) * (d * s))
  have hw (j : Fin μ.length) (X : BlockShape (e * μ.size j)) :
      Character.distribution (μi j) (π j) (hπ j) (rotationCosetTest hϖ X (d * μ.size j)) =
        if X = BlockShape.singletons (e * μ.size j) then w j else 0 :=
    hblock j (μi j) (hμi j) X (d * s)
  have h := distribution_normalizedProductInduced_rotationCoset hϖ A μ hN hN he hde
    π hπ μi hμi w hw μG hμG f (rotationCosetTest_apply hϖ C _)
  rw [h, rotationTraceTableCount r s hr hs α]
  have hlen : μ.length = r := Nat.mul_one r
  by_cases hα : α = BlockShape.singletons s
  · simp only [hα, ite_true, Nat.cast_one, one_mul]
    calc
      ∏ j, w j = ∏ j : Fin r, ((χ ^ j.val) a : ℂ) ^ (d * s) *
          (-1 : ℂ) ^ (((e * s - 1 : ℕ) : ℤ) * (d * s)) :=
        Fintype.prod_equiv (finCongr hlen) w _ fun _ => rfl
      _ = _ := by
        simp only [MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
        exact steinbergWeights_prod hr (Nat.mul_pos he hs) hz (d * s)
  · simp [hα]

end Langlands.BaseChange
