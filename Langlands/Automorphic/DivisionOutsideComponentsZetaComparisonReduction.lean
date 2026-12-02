import Langlands.Automorphic.DivisionMemberSphericalZetaQuotientStatement
import Langlands.Automorphic.DivisionMemberZetaCharacterChangeStatement
import Langlands.Automorphic.DivisionMemberZetaHaarChange
import Langlands.Automorphic.DivisionOutsideComponentsSemilocalZetaComparisonStatement
import Langlands.LocalField.Normalization.Proof
import Langlands.Representation.RankinSelberg.RationalEvaluation

/-! # Reduction of the comparison of local zeta quotients on `Ω` -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.HarmonicAnalysis
  Langlands.Automorphic.DiscreteHeckeIsolation Langlands.RankinSelberg

private def zetaQuotient (q : ℕ) (R R' : RatFunc ℂ) (t : ℝ) : ℂ :=
  R'.eval (RingHom.id ℂ) (spectralPoint q (1 - (t : ℂ))) /
    R.eval (RingHom.id ℂ) (spectralPoint q t)

private theorem eventually_ne_zero_of_finite_zeros {f : ℝ → ℂ}
    (h : {t : ℝ | f t = 0}.Finite) : ∀ᶠ t : ℝ in Filter.atTop, f t ≠ 0 := by
  obtain ⟨a, ha⟩ := h.bddAbove
  filter_upwards [Filter.eventually_gt_atTop a] with t ht ht0
  exact (not_le_of_gt ht) (ha ht0)

private theorem eventually_zetaQuotient_ne_zero {q : ℕ} (hq : 1 < q)
    {R R' : RatFunc ℂ} (hR : R ≠ 0) (hR' : R' ≠ 0) :
    ∀ᶠ t : ℝ in Filter.atTop, zetaQuotient q R R' t ≠ 0 := by
  filter_upwards [
    eventually_ne_zero_of_finite_zeros (finite_spectralPoint_roots hq (RatFunc.num_ne_zero hR)),
    eventually_ne_zero_of_finite_zeros (finite_spectralPoint_roots hq (RatFunc.denom_ne_zero R)),
    eventually_ne_zero_of_finite_zeros
      (finite_reflected_spectralPoint_roots hq (RatFunc.num_ne_zero hR')),
    eventually_ne_zero_of_finite_zeros
      (finite_reflected_spectralPoint_roots hq (RatFunc.denom_ne_zero R'))] with t hn hd hn' hd'
  simpa only [zetaQuotient, RatFunc.eval, Polynomial.eval₂_id] using
    div_ne_zero (div_ne_zero hn' hd') (div_ne_zero hn hd)

private theorem eventually_prod_eq_of_sdiff {Index : Type*} [DecidableEq Index]
    {Ω S : Finset Index} (hΩ : Ω ⊆ S) {Q Q₁ : Index → ℝ → ℂ} {c : ℂ}
    (hprod : ∀ᶠ t : ℝ in Filter.atTop, ∏ w ∈ S, Q w t = c * ∏ w ∈ S, Q₁ w t)
    (hcommon : ∀ w ∈ S \ Ω, ∀ᶠ t : ℝ in Filter.atTop, Q w t ≠ 0 ∧ Q w t = Q₁ w t) :
    ∀ᶠ t : ℝ in Filter.atTop, ∏ w ∈ Ω, Q w t = c * ∏ w ∈ Ω, Q₁ w t := by
  rw [← Filter.eventually_all_finset] at hcommon
  filter_upwards [hprod, hcommon] with t heq ht
  have hne : (∏ w ∈ S \ Ω, Q w t) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w hw => (ht w hw).1
  have hsame : ∏ w ∈ S \ Ω, Q₁ w t = ∏ w ∈ S \ Ω, Q w t :=
    Finset.prod_congr rfl fun w hw => (ht w hw).2.symm
  rw [← Finset.prod_sdiff (f := fun w => Q w t) hΩ,
    ← Finset.prod_sdiff (f := fun w => Q₁ w t) hΩ, hsame, mul_left_comm c] at heq
  exact mul_left_cancel₀ hne heq

open RationalEvaluation (RegularAt) in
private theorem eventually_zetaQuotient_scaled {q : ℕ} (hq : 1 < q)
    {b : ℂ} (hb : b ≠ 0) (d : ℂ) (M R R' : RatFunc ℂ) :
    ∀ᶠ t : ℝ in Filter.atTop,
      zetaQuotient q (RatFunc.C b * R) (RatFunc.C d * M * (RatFunc.C (b * b) * R')) t =
        (b * d) * M.eval (RingHom.id ℂ) (spectralPoint q (1 - (t : ℂ))) *
          zetaQuotient q R R' t := by
  have hconst {z k : ℂ} : RegularAt (RatFunc.C k) z := by
    simp [RegularAt, RatFunc.denom_C]
  filter_upwards [
    eventually_ne_zero_of_finite_zeros (finite_spectralPoint_roots hq (RatFunc.denom_ne_zero R)),
    eventually_ne_zero_of_finite_zeros
      (finite_reflected_spectralPoint_roots hq (RatFunc.denom_ne_zero M)),
    eventually_ne_zero_of_finite_zeros
      (finite_reflected_spectralPoint_roots hq (RatFunc.denom_ne_zero R'))] with t hr hm hr'
  have hR : RegularAt R (spectralPoint q t) := hr
  have hM : RegularAt M (spectralPoint q (1 - (t : ℂ))) := hm
  have hR' : RegularAt R' (spectralPoint q (1 - (t : ℂ))) := hr'
  simp only [zetaQuotient, RationalEvaluation.eval_mul (hconst.mul hM) (hconst.mul hR'),
    RationalEvaluation.eval_mul hconst hM, RationalEvaluation.eval_mul hconst hR',
    RationalEvaluation.eval_mul hconst hR, RatFunc.eval_C, RingHom.id_apply]
  let x := M.eval (RingHom.id ℂ) (spectralPoint q (1 - (t : ℂ)))
  let y := R'.eval (RingHom.id ℂ) (spectralPoint q (1 - (t : ℂ)))
  let z := R.eval (RingHom.id ℂ) (spectralPoint q t)
  change (d * x * (b * b * y)) / (b * z) = (b * d) * x * (y / z)
  calc
    _ = (b * d) * x * ((b * y) / (b * z)) := by
      rw [← mul_div_assoc]
      congr 1
      ring
    _ = _ := by rw [mul_div_mul_left _ _ hb]

private theorem prod_scaled_comparison {Index : Type*} {Ω : Finset Index}
    {Q Q₁ M b b₁ : Index → ℂ} {c : ℂ}
    (hprod : ∏ w ∈ Ω, Q w = c * ∏ w ∈ Ω, Q₁ w)
    (hb₁ : (∏ w ∈ Ω, b₁ w) ≠ 0) :
    ∏ w ∈ Ω, b w * M w * Q w =
      ((∏ w ∈ Ω, b w) * c / (∏ w ∈ Ω, b₁ w)) * ∏ w ∈ Ω, b₁ w * M w * Q₁ w := by
  simp only [Finset.prod_mul_distrib]
  rw [hprod]
  let B := ∏ w ∈ Ω, b w
  let B₁ := ∏ w ∈ Ω, b₁ w
  let P := ∏ w ∈ Ω, M w
  let V := ∏ w ∈ Ω, Q₁ w
  change B * P * (c * V) = (B * c / B₁) * (B₁ * P * V)
  calc
    _ = (B * c) * (P * V) := by ring
    _ = ((B * c / B₁) * B₁) * (P * V) :=
      congrArg (· * (P * V)) (div_mul_cancel₀ (B * c) hb₁).symm
    _ = _ := by ring

/-- Semilocal comparison, equality at the spherical places, and transport of
the local pairs under additive character change imply the comparison on `Ω`
for prescribed characters and Haar measures. -/
def DivisionOutsideComponentsZetaComparisonReductionStatement : Prop :=
  DivisionOutsideComponentsSemilocalZetaComparisonStatement →
  DivisionMemberSphericalZetaQuotientStatement →
  DivisionMemberZetaCharacterChangeStatement →
  DivisionOutsideComponentsZetaComparisonStatement

-- Compare group schemes through their bases when elaborating applications of
-- the statements, whose finite-dimensionality instances are proof-irrelevant.
set_option allowUnsafeReducibility true in
attribute [local irreducible] FiniteAlgebraUnits.groupScheme

local instance zetaReductionUnitsIsAffine {k B : Type} [Field k] [Ring B] [Algebra k B]
    {n : ℕ} (b : Module.Basis (Fin n) k B) :
    IsAffine (FiniteAlgebraUnits.groupScheme b).X.left :=
  FiniteAlgebraUnits.groupScheme_isAffine b

local instance zetaReductionUnitsSmooth {k B : Type} [Field k] [Ring B] [Algebra k B]
    {n : ℕ} (b : Module.Basis (Fin n) k B) :
    Smooth (FiniteAlgebraUnits.groupScheme b).X.hom :=
  FiniteAlgebraUnits.groupScheme_smooth b

set_option maxHeartbeats 1500000 in
/-- Cancel the common spherical quotients on `S \ Ω` and transport the remaining
zeta pairs to the prescribed local characters and measures. -/
theorem divisionOutsideComponentsZetaComparisonReduction :
    DivisionOutsideComponentsZetaComparisonReductionStatement := by
  classical
  intro hsemilocal hspherical hcharacter E _ _ r A _ _ _ hcentral hrank hdivision hG' Ω s χ H _ _ _ σ hσ
    ψ T T₁ meas meas₁ hT hT₁ hHaar hHaar₁
  obtain ⟨S, hΩ, ψ₀, meas₀, R, R', R₁, R₁', c, hc, hHaar₀, hR, hR₁, hprod⟩ :=
    hsemilocal E r A hcentral hrank hdivision hG' Ω s χ H σ hσ T T₁ hT hT₁
  let q (w : Langlands.Global.FinitePlace E) := (CompletionPadic.topologicalData w).residueCardinality
  have hq (w : Langlands.Global.FinitePlace E) : 1 < q w :=
    (CompletionPadic.topologicalData w).residueCardinality_gt_one
  let Q w := zetaQuotient (q w) (R w) (R' w)
  let Q₁ w := zetaQuotient (q w) (R₁ w) (R₁' w)
  have hcommon : ∀ w ∈ S \ Ω, ∀ᶠ t : ℝ in Filter.atTop, Q w t ≠ 0 ∧ Q w t = Q₁ w t := by
    intro w hw
    obtain ⟨hwS, hwΩ⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨hR'ne, heq⟩ := hspherical E r A hcentral hrank hdivision hG' w
      (s w hwΩ) (χ w hwΩ) (ψ₀ w) T T₁ (meas₀ w) (R w) (R' w) (R₁ w) (R₁' w)
      hT.1 hT₁.1 (hT.2.1 w hwΩ) (hT₁.2.1 w hwΩ) (hHaar₀ w hwS)
      (hR w hwS).1 (hR w hwS).2 (hR₁ w hwS).1 (hR₁ w hwS).2
    exact (eventually_zetaQuotient_ne_zero (hq w) (hR w hwS).1 hR'ne).and heq
  have hprodΩ := eventually_prod_eq_of_sdiff hΩ (Q := Q) (Q₁ := Q₁) hprod hcommon
  choose! a ha _ hscale using fun w (hw : w ∈ Ω) =>
    divisionMemberZetaHaarChange E A hG' w (ψ₀ w) (r + 1) T (meas₀ w) (meas w)
      (hHaar₀ w (hΩ hw)) (hHaar w hw)
  choose! a₁ ha₁ _ hscale₁ using fun w (hw : w ∈ Ω) =>
    divisionMemberZetaHaarChange E A hG' w (ψ₀ w) (r + 1) T₁ (meas₀ w) (meas₁ w)
      (hHaar₀ w (hΩ hw)) (hHaar₁ w hw)
  let b w : ℂ := ((a w : ℝ) : ℂ)
  let b₁ w : ℂ := ((a₁ w : ℝ) : ℂ)
  have hb (w) (hw : w ∈ Ω) : b w ≠ 0 := by
    change ((a w : ℝ) : ℂ) ≠ 0
    exact_mod_cast (ha w hw).ne'
  have hb₁ (w) (hw : w ∈ Ω) : b₁ w ≠ 0 := by
    change ((a₁ w : ℝ) : ℂ) ≠ 0
    exact_mod_cast (ha₁ w hw).ne'
  choose M _ hchange using fun w =>
    hcharacter E r A hcentral hrank hdivision hG' w (ψ₀ w) (ψ w)
  let Rnew w := RatFunc.C (b w) * R w
  let R₁new w := RatFunc.C (b₁ w) * R₁ w
  let D w := RatFunc.C (b w * b w) * R' w
  let D₁ w := RatFunc.C (b₁ w * b₁ w) * R₁' w
  choose! d hd hpair using fun w (hw : w ∈ Ω) =>
    hchange w T hT.1 (meas w) (hHaar w hw) (Rnew w) (D w)
      (hscale w hw _ _ (hR w (hΩ hw)).2)
  choose! d₁ hd₁ hpair₁ using fun w (hw : w ∈ Ω) =>
    hchange w T₁ hT₁.1 (meas₁ w) (hHaar₁ w hw) (R₁new w) (D₁ w)
      (hscale₁ w hw _ _ (hR₁ w (hΩ hw)).2)
  let R'new w := RatFunc.C (d w) * M w * D w
  let R₁'new w := RatFunc.C (d₁ w) * M w * D₁ w
  have hB : (∏ w ∈ Ω, b w * d w) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w hw => mul_ne_zero (hb w hw) (hd w hw)
  have hB₁ : (∏ w ∈ Ω, b₁ w * d₁ w) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w hw => mul_ne_zero (hb₁ w hw) (hd₁ w hw)
  refine ⟨Rnew, R'new, R₁new, R₁'new, (∏ w ∈ Ω, b w * d w) * c / (∏ w ∈ Ω, b₁ w * d₁ w),
    div_ne_zero (mul_ne_zero hB hc) hB₁, ?_, ?_, ?_⟩
  · intro w hw
    exact ⟨mul_ne_zero (by simpa using hb w hw) (hR w (hΩ hw)).1, hpair w hw⟩
  · intro w hw
    exact ⟨mul_ne_zero (by simpa using hb₁ w hw) (hR₁ w (hΩ hw)).1, hpair₁ w hw⟩
  let Mval w (t : ℝ) := (M w).eval (RingHom.id ℂ) (spectralPoint (q w) (1 - (t : ℂ)))
  have htransport : ∀ᶠ t : ℝ in Filter.atTop, ∀ w ∈ Ω,
      zetaQuotient (q w) (Rnew w) (R'new w) t = b w * d w * Mval w t * Q w t ∧
      zetaQuotient (q w) (R₁new w) (R₁'new w) t = b₁ w * d₁ w * Mval w t * Q₁ w t := by
    rw [Filter.eventually_all_finset]
    intro w hw
    exact (eventually_zetaQuotient_scaled (hq w) (hb w hw) (d w) (M w) (R w) (R' w)).and
      (eventually_zetaQuotient_scaled (hq w) (hb₁ w hw) (d₁ w) (M w) (R₁ w) (R₁' w))
  filter_upwards [hprodΩ, htransport] with t hprodt ht
  change ∏ w ∈ Ω, zetaQuotient (q w) (Rnew w) (R'new w) t =
     ((∏ w ∈ Ω, b w * d w) * c / (∏ w ∈ Ω, b₁ w * d₁ w)) *
       ∏ w ∈ Ω, zetaQuotient (q w) (R₁new w) (R₁'new w) t
  rw [Finset.prod_congr rfl (fun w hw => (ht w hw).1),
    Finset.prod_congr rfl (fun w hw => (ht w hw).2)]
  exact prod_scaled_comparison hprodt hB₁

end Langlands.Automorphic.DivisionHeckeClass
