import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentCompact
import Langlands.Representation.NormalizedIntertwining.CocyclePrinciple
import Langlands.Representation.NormalizedIntertwining.HolomorphyOnInversions

/-! # Continuation of the adjacent integral comparison -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis MeasureTheory RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} (B : BlockShape N) {i j : Fin B.length} (hij : i.val + 1 = j.val)
  (π : Blocks.{uF, uV} T B)

local notation "t" => Equiv.swap i j
local notation "B'" => permutedShape B t
local notation "π'" => permutedBlocks (T := T) (B := B) t π
local notation "Q" => Shahidi.twoBlocks (B.size i) (B.size j) (B.positive i) (B.positive j)
local notation "ρ" => adjacentPairBlocks B hij π
local notation "τ" => Equiv.swap (0 : Fin 2) 1
local notation "Q'" => permutedShape (Q) τ
local notation "ρ'" => permutedBlocks (T := T) (B := Q) τ (ρ)

/-- Select the two parameters of the adjacent pair by a continuous linear map. -/
def adjacentPairParameterCLM : (Fin B.length → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (![i, j] a)

theorem adjacentPairParameterCLM_apply (s : Fin B.length → ℂ) :
    adjacentPairParameterCLM B (i := i) (j := j) s = adjacentPairParameter B hij s :=
  funext fun a => (adjacentPairParameter_apply B hij s a).symm

private theorem adjacentPair_commonChamber (c c₂ : ℝ) :
    ∃ U : Set (Fin B.length → ℂ), IsOpen U ∧ U.Nonempty ∧
      ∀ s ∈ U,
        (∀ ij ∈ permutationInversions B.length t, c < (s ij.1 - s ij.2).re) ∧
          (∀ ab ∈ permutationInversions 2 τ,
            c₂ < (adjacentPairParameter B hij s ab.1 - adjacentPairParameter B hij s ab.2).re) := by
  let C := max c c₂
  let U : Set (Fin B.length → ℂ) := {s | C < (s i - s j).re}
  have ho : IsOpen U :=
    isOpen_lt continuous_const (Complex.continuous_re.comp ((continuous_apply i).sub (continuous_apply j)))
  have hji : j ≠ i := by
    intro h
    rw [h] at hij
    omega
  let s₀ : Fin B.length → ℂ := Function.update 0 i ((C + 1 : ℝ) : ℂ)
  have hi : s₀ i = ((C + 1 : ℝ) : ℂ) := Function.update_self _ _ _
  have hj : s₀ j = 0 := Function.update_of_ne hji _ _
  have hs₀ : s₀ ∈ U := by
    change C < (s₀ i - s₀ j).re
    rw [hi, hj, sub_zero, Complex.ofReal_re]
    exact lt_add_one C
  refine ⟨U, ho, ⟨s₀, hs₀⟩, fun s hs => ⟨?_, ?_⟩⟩
  · rw [permutationInversions_swap_adjacent hij.symm]
    intro ij hij'
    obtain rfl := Finset.mem_singleton.mp hij'
    exact (le_max_left c c₂).trans_lt hs
  · rw [permutationInversions_swap_adjacent (i := (0 : Fin 2)) (j := 1) rfl]
    intro ab hab
    obtain rfl := Finset.mem_singleton.mp hab
    simpa only [adjacentPairParameter_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using
      (le_max_right c c₂).trans_lt hs

private theorem denominator_smul_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {x y : V} :
    b • x = a • y ↔ a⁻¹ • x = b⁻¹ • y := by
  have ha' : (a * b) * a⁻¹ = b := by rw [mul_right_comm, mul_inv_cancel₀ ha, one_mul]
  have hb' : (a * b) * b⁻¹ = a := by rw [mul_assoc, mul_inv_cancel₀ hb, mul_one]
  constructor
  · intro h
    apply (smul_right_injective V (mul_ne_zero ha hb))
    simpa only [smul_smul, ha', hb'] using h
  · intro h
    simpa only [smul_smul, ha', hb'] using congrArg (fun v : V => (a * b) • v) h

section Continuation

variable
  (P : RationalFamily π (permutedBlocks (Equiv.swap i j) π) id
    (permutedParameter (Equiv.swap i j)))
  (P₂ : RationalFamily (adjacentPairBlocks B hij π)
    (permutedBlocks (Equiv.swap (0 : Fin 2) 1) (adjacentPairBlocks B hij π)) id
    (permutedParameter (Equiv.swap (0 : Fin 2) 1)))

set_option maxHeartbeats 1500000 in
/-- After clearing denominators the adjacent comparison holds at every parameter. -/
theorem compactRestriction_adjacentPairNumerator
    (ν : letI := T.topology; letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier)
    (hν : letI := T.topology; letI := borel F.Carrier; SigmaFinite ν.measure) :
    letI := T.topology
    letI : MeasurableSpace F.Carrier := borel F.Carrier
    IsUnnormalizedPresentation ν.measure (t) π P →
    IsUnnormalizedPresentation (B := Q) ν.measure (τ) (ρ) P₂ →
    ∀ (s : Fin B.length → ℂ) (α : AdjacentCompactOutsideDual B hij π)
      (f : induced T B π s) (g : maximalCompact T N),
      P₂.denAt (adjacentPairParameter B hij s) •
          adjacentPairCompactOutputMap B hij π (adjacentPairCompactValue B hij π α) g
            (compactRestriction (P.num s f)) =
        P.denAt s • compactRestriction
          (P₂.num (adjacentPairParameter B hij s)
            (adjacentPairSlice B hij π s (adjacentOutsideDualAt B hij π s α) g.val f)) := by
  let := T.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  rintro ⟨c, hP⟩ ⟨c₂, hP₂⟩ s α f g
  let Z := adjacentPairParameterCLM B (i := i) (j := j)
  let K := adjacentPairCompactMap B hij π (adjacentPairCompactValue B hij π α) g
  let K' := adjacentPairCompactOutputMap B hij π (adjacentPairCompactValue B hij π α) g
  let w := compactRestriction (T := T) (B := B) (π := π) (s := s) f
  let X (u : Fin B.length → ℂ) := K' (P.chartNumerator (parameterPoint T u) w)
  let Y (u : Fin B.length → ℂ) := P₂.chartNumerator (parameterPoint T (Z u)) (K w)
  let H (u : Fin B.length → ℂ) := P₂.denAt (Z u) • X u - P.denAt u • Y u
  have hX : IsEntireFamily X := (P.isEntireFamily_chartNumerator w).map K'
  have hY : IsEntireFamily Y := (P₂.isEntireFamily_chartNumerator (K w)).comp_clm Z
  have hH : IsEntireFamily H :=
    (hX.smul ((isEntire_regularEval T P₂.den).comp_clm Z)).sub
      (hY.smul (isEntire_regularEval T P.den))
  obtain ⟨U, ho, hne, hU⟩ := adjacentPair_commonChamber B hij c c₂
  have hz (u : Fin B.length → ℂ) (hu : u ∈ U) : H u = 0 := by
    let f' := extendParameter f u
    let β := adjacentOutsideDualAt B hij π u α
    let f₂ := adjacentPairSlice B hij π u β g.val f'
    let z := adjacentPairParameter B hij u
    have hZ : Z u = z := adjacentPairParameterCLM_apply B hij u
    obtain ⟨ha, ha'⟩ := hP u (hU u hu).1
    obtain ⟨hb, hb'⟩ := hP₂ z (hU u hu).2
    have h := compactRestriction_adjacentPairIntegral B hij π u ν hν ha' hb' α f' g
    have hf' : compactRestriction f' = w := compactRestriction_extendParameter f u
    have hf₂ : compactRestriction f₂ = K w :=
      (compactRestriction_adjacentPairSlice_fixed B hij π u α g f').trans (congrArg K hf')
    have hx : compactRestriction (P.value u f') =
        (P.denAt u)⁻¹ • P.chartNumerator (parameterPoint T u) w := by
      change compactRestriction ((P.denAt u)⁻¹ • P.num u f') = _
      rw [map_smul, P.chart, hf']
    have hy : compactRestriction (P₂.value z f₂) =
        (P₂.denAt z)⁻¹ • Y u := by
      change compactRestriction ((P₂.denAt z)⁻¹ • P₂.num z f₂) = _
      rw [map_smul, P₂.chart, hf₂]
      exact congrArg (fun a => (P₂.denAt z)⁻¹ • P₂.chartNumerator (parameterPoint T a) (K w)) hZ.symm
    have hl := (congrArg K' hx).trans (K'.map_smul _ _)
    have h' : (P.denAt u)⁻¹ • X u = (P₂.denAt z)⁻¹ • Y u := hl.symm.trans (h.trans hy)
    have hc := (denominator_smul_iff ha hb).2 h'
    exact sub_eq_zero.mpr ((congrArg (fun a => P₂.denAt a • X u) hZ).trans hc)
  have h := sub_eq_zero.mp (hH.eq_zero_of_eqOn_open ho hne hz s)
  have hZ := adjacentPairParameterCLM_apply B hij s
  have hx : X s = K' (compactRestriction (P.num s f)) :=
    congrArg K' (P.chart s f).symm
  let f₂ := adjacentPairSlice B hij π s (adjacentOutsideDualAt B hij π s α) g.val f
  have hf₂ : compactRestriction f₂ = K w :=
    compactRestriction_adjacentPairSlice_fixed B hij π s α g f
  have hy : Y s = compactRestriction (P₂.num (adjacentPairParameter B hij s) f₂) :=
    (congrArg (fun a => P₂.chartNumerator (parameterPoint T a) (K w)) hZ).trans
      ((congrArg (P₂.chartNumerator (parameterPoint T (adjacentPairParameter B hij s))) hf₂.symm).trans
        (P₂.chart (adjacentPairParameter B hij s) f₂).symm)
  exact ((congrArg₂ (fun a x => P₂.denAt a • x) hZ hx).symm.trans h).trans
    (congrArg (fun y => P.denAt s • y) hy)

/-- On the common regular locus the compact chart comparison commutes with
the rationally continued operators. -/
theorem compactRestriction_adjacentPairValue
    (ν : letI := T.topology; letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier)
    (hν : letI := T.topology; letI := borel F.Carrier; SigmaFinite ν.measure) :
    letI := T.topology
    letI : MeasurableSpace F.Carrier := borel F.Carrier
    IsUnnormalizedPresentation ν.measure (t) π P →
    IsUnnormalizedPresentation (B := Q) ν.measure (τ) (ρ) P₂ →
    ∀ (s : Fin B.length → ℂ), P.IsRegularAt s →
      P₂.IsRegularAt (adjacentPairParameter B hij s) →
      ∀ (α : AdjacentCompactOutsideDual B hij π) (f : induced T B π s) (g : maximalCompact T N),
        adjacentPairCompactOutputMap B hij π (adjacentPairCompactValue B hij π α) g
            (compactRestriction (P.value s f)) =
          compactRestriction (P₂.value (adjacentPairParameter B hij s)
            (adjacentPairSlice B hij π s (adjacentOutsideDualAt B hij π s α) g.val f)) := by
  let := T.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  intro hP hP₂ s hs hs₂ α f g
  let z := adjacentPairParameter B hij s
  let f₂ := adjacentPairSlice B hij π s (adjacentOutsideDualAt B hij π s α) g.val f
  let K' := adjacentPairCompactOutputMap B hij π (adjacentPairCompactValue B hij π α) g
  change K' (compactRestriction ((P.denAt s)⁻¹ • P.num s f)) =
    compactRestriction ((P₂.denAt z)⁻¹ • P₂.num z f₂)
  simp only [map_smul]
  exact (denominator_smul_iff hs hs₂).1
    (compactRestriction_adjacentPairNumerator B hij π P P₂ ν hν hP hP₂ s α f g)

end Continuation

end Langlands.NormalizedIntertwining
