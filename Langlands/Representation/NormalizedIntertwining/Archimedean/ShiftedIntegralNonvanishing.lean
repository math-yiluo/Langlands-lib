import Langlands.Representation.NormalizedIntertwining.Archimedean.IntertwiningIntegralNonvanishing
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedStrictTransfer

/-!
# Testing regular normalized values by shifted integrals

Suppose a smooth, `K`-finite, left-parabolic-invariant multiplier agrees along an
integration cell with a change of exponents. The integral of an input multiplied
by this function is then the integral of the original input at the shifted parameter.
After clearing denominators the identity extends to the regular normalized value.
-/

noncomputable section

open Matrix MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric
  Langlands.Analysis.SeveralComplex
open Langlands.Archimedean.TranslateFinite (IsTranslateFinite)

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-- The exponent change `d` along every right translate of the inversion cell is given by
multiplication by a smooth, `K`-finite function invariant under the left block parabolic.
The multiplier may depend on the right translate. -/
def HasInversionWeightMultipliers (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))
    (d : Fin B.length → ℂ) : Prop :=
  ∀ g : Langlands.GeneralLinear N F, ∃ w : Langlands.GeneralLinear N F → ℂ,
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ w ∧
      (∀ p ∈ B.parabolic F, ∀ h, w (p * h) = w h) ∧
      IsTranslateFinite (fun k : unitaryCompact F N => (k : Langlands.GeneralLinear N F)) w ∧
      ∀ x, w (inversionIntegralArgument σ x g) =
        exponentWeight B d (inversionIntegralArgument σ x g)

private theorem exponentWeight_add_apply (d e : Fin B.length → ℂ)
    (g : Langlands.GeneralLinear N F) :
    exponentWeight B (d + e) g = exponentWeight B d g * exponentWeight B e g := by
  simp only [exponentWeight, Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.exp_add]

variable {ι : Type} [Fintype ι] {B' : BlockShape N} {π : Blocks F B} {π' : Blocks F B'}
  {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}

private def MeromorphicFamily.evalFlatNum (P : MeromorphicFamily π π' θ θ')
    (s : Fin B.length → ℂ) (f : inducedKFinite π s) (g : Langlands.GeneralLinear N F)
    (t : ι → ℂ) : ℂ :=
  ((P.num t).1 (changeExponents B π s (θ t) f) : Langlands.GeneralLinear N F → ℂ) g

private theorem MeromorphicFamily.differentiable_evalFlatNum
    (P : MeromorphicFamily π π' θ θ') (hθ' : Differentiable ℂ θ')
    (s : Fin B.length → ℂ) (f : inducedKFinite π s) (g : Langlands.GeneralLinear N F) :
    Differentiable ℂ (P.evalFlatNum s f g) := by
  obtain ⟨q, k, rfl⟩ := exists_parabolic_mul_unitary (B := B') g
  let m := B'.leviProjection F q
  have hC : P.evalFlatNum s f (q.val * k.val) = fun t =>
      inducingCharacter B' (θ' t) m * P.chartNumerator t (compactRestriction f) k m := by
    funext t
    unfold MeromorphicFamily.evalFlatNum
    rw [apply_parabolic_mul_unitary, P.chart, compactRestriction_changeExponents]
  rw [hC]
  refine Differentiable.mul ?_ (P.chartNumerator_differentiable _ _ _)
  unfold inducingCharacter
  intro t
  apply HasFDerivAt.differentiableAt
  refine HasFDerivAt.finsetProd (g' := fun i => fderiv ℂ (fun u =>
    ((((normalizedDeterminantAbs F (B'.size i) (m i) : ℝ≥0ˣ) : ℝ≥0) : ℝ) : ℂ) ^
      (θ' u i + (blockHalfExponent B'.size i : ℂ))) t) fun i _ => ?_
  exact ((((differentiable_apply i).comp hθ').add_const _).const_cpow
    (.inl (Complex.ofReal_ne_zero.mpr
      (NNReal.coe_ne_zero.mpr (normalizedDeterminantAbs F (B'.size i) (m i)).ne_zero)))) t
      |>.hasFDerivAt

variable [MeasurableSpace F] {S : ParameterSystem F} {a : Fˣ}
  {σ : Equiv.Perm (Fin B.length)}

set_option maxHeartbeats 1500000 in
/-- At a regular normalized value with nonzero scalar normalizing denominator, a shift past
the convergence threshold transfers nonvanishing from the convergent integral. -/
theorem normalizedValue_ne_zero_of_inversionWeightMultipliers [BorelSpace F]
    (κ : LeviTensor.CompactFactor F N) {s : Fin B.length → ℂ}
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hden : ∀ ds, IsBlockParameters S π ds → normalizingDenominator S σ ds a s ≠ 0)
    (hshift : ∀ c : ℝ, ∃ d : Fin B.length → ℂ, HasInversionWeightMultipliers (F := F) B σ d ∧
      ∀ ij ∈ permutationInversions B.length σ,
        0 ≤ (d ij.1 - d ij.2).re ∧ c < ((s + d) ij.1 - (s + d) ij.2).re)
    (hf : ∀ t : Fin B.length → ℂ, ∃ f : inducedKFinite π t, f ≠ 0)
    {A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : IsNormalizedValue S a σ π s A) : A ≠ 0 := by
  obtain ⟨P, ⟨ds, U, hds, ⟨c, hU⟩, hrel⟩, hPs, rfl⟩ := hA
  obtain ⟨d, hw, hd⟩ := hshift c
  have hsd := hU (s + d) (fun ij hij => (hd ij hij).2)
  obtain ⟨f₀, hf₀⟩ := hf (s + d)
  intro hzero
  have hnum : P.num s = 0 :=
    (smul_eq_zero.mp (show (P.den s)⁻¹ • P.num s = 0 from hzero)).resolve_left
      (inv_ne_zero hPs)
  apply isIntertwiningIntegral_ne_zero κ hsd.2 hf₀
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext g
  obtain ⟨w, hws, hwP, hwK, hwcell⟩ := hw g
  let v : inducedKFinite π s := ⟨_, mul_mem_inducedKFinite B hws hwP hwK
    (changeExponents B π (s + d) s f).2⟩
  let L (t : Fin B.length → ℂ) := P.evalFlatNum s v g t
  let R (t : Fin B.length → ℂ) := U.evalFlatNum (s + d) f g t
  let num := normalizingNumerator S σ ds
  let den := normalizingDenominator S σ ds a
  let V : Set (Fin B.length → ℂ) :=
    {t | ∀ ij ∈ permutationInversions B.length σ, c < (t ij.1 - t ij.2).re}
  have hV : IsOpen V ∧ V.Nonempty := inversionChamber_open_nonempty (B := B) (σ := σ) c
  have hL : Differentiable ℂ L := P.differentiable_evalFlatNum
    (differentiable_pi.mpr fun i => differentiable_apply (σ⁻¹ i)) s v g
  have hR : Differentiable ℂ R := U.differentiable_evalFlatNum
    (differentiable_pi.mpr fun i => differentiable_apply (σ⁻¹ i)) (s + d) f g
  have hdiffer : Differentiable ℂ (fun t =>
      num t * U.den (t + d) * L t - P.den t * den t * R (t + d)) :=
    (((normalizingNumerator_differentiable (S := S) σ ds).mul
      (U.den_differentiable.comp (differentiable_id.add_const d))).mul hL).sub
    ((P.den_differentiable.mul (normalizingDenominator_differentiable σ ds a hε)).mul
      (hR.comp (differentiable_id.add_const d)))
  have hcell (t : Fin B.length → ℂ) (x : InversionCoordinates B σ → F) :
      (changeExponents B π s t v).val (inversionIntegralArgument σ x g) =
        (changeExponents B π (s + d) (t + d) f).val (inversionIntegralArgument σ x g) := by
    let z := inversionIntegralArgument σ x g
    change exponentWeight B (t - s) z * (w z * (exponentWeight B (s - (s + d)) z * f.val z)) =
      exponentWeight B (t + d - (s + d)) z * f.val z
    rw [hwcell x, sub_add_eq_sub_sub, sub_self, zero_sub, add_sub_add_right_eq_sub,
      ← mul_assoc (exponentWeight B d z), ← exponentWeight_add_apply, add_neg_cancel]
    simp [exponentWeight]
  have heq (t) (ht : t ∈ V) : num t * U.den (t + d) * L t = P.den t * den t * R (t + d) := by
    have ht' : t + d ∈ V := by
      intro ij hij
      have hg := ht ij hij
      have hδ := (hd ij hij).1
      simp only [Pi.add_apply, Complex.sub_re, Complex.add_re] at hg hδ ⊢
      linarith
    obtain ⟨hUt, htint⟩ := hU t ht
    obtain ⟨hUtd, htdint⟩ := hU (t + d) ht'
    have he := ((htint (changeExponents B π s t v) g).2).symm.trans
      ((MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (hcell t))).trans
        (htdint (changeExponents B π (s + d) (t + d) f) g).2)
    change (U.den t)⁻¹ * U.evalFlatNum s v g t = (U.den (t + d))⁻¹ * R (t + d) at he
    have hcross : U.den (t + d) * U.evalFlatNum s v g t = U.den t * R (t + d) := by
      have h := (div_eq_div_iff hUt hUtd).mp
        (show U.evalFlatNum s v g t / U.den t = R (t + d) / U.den (t + d) by
          simpa only [div_eq_mul_inv, mul_comm] using he)
      simpa only [mul_comm] using h
    have h := congrArg (fun T : InducedMap π t (permutedBlocks σ π) (permutedParameter σ t) =>
      (T.1 (changeExponents B π s t v)).val g) (hrel t)
    change (num t * U.den t) * L t = (P.den t * den t) * U.evalFlatNum s v g t at h
    apply mul_left_cancel₀ hUt
    calc
      U.den t * (num t * U.den (t + d) * L t) = U.den (t + d) * ((num t * U.den t) * L t) := by ring
      _ = (P.den t * den t) * (U.den (t + d) * U.evalFlatNum s v g t) := by rw [h]; ring
      _ = U.den t * (P.den t * den t * R (t + d)) := by rw [hcross]; ring
  obtain ⟨u, hu⟩ := hV.2
  have hz := eq_zero_of_eventuallyEq_zero hdiffer
    (Filter.eventually_of_mem (hV.1.mem_nhds hu) fun t ht => sub_eq_zero.mpr (heq t ht))
  have hEq := sub_eq_zero.mp (congrFun hz s)
  have hLs : L s = 0 := by
    simp [L, MeromorphicFamily.evalFlatNum, hnum]
  rw [hLs, mul_zero] at hEq
  have hRs := (mul_eq_zero.mp hEq.symm).resolve_left (mul_ne_zero hPs (hden ds hds))
  have hfid : changeExponents B π (s + d) (s + d) f = f := by
    apply Subtype.ext
    funext z
    change exponentWeight B (s + d - (s + d)) z * f.val z = f.val z
    simp [exponentWeight]
  change (U.den (s + d))⁻¹ * ((U.num (s + d)).1 f).val g = 0
  simp only [R, MeromorphicFamily.evalFlatNum, id_eq, hfid] at hRs
  exact mul_eq_zero_of_right _ hRs

end Langlands.NormalizedIntertwining.Archimedean
