import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizePresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedParameters
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedStrictTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictionRegular

/-!
# Values of restricted discrete series intertwiners

For discrete series blocks, the scalar normalization is independent of the
presentation. A regular ambient normalized value determines every regular
value of the affine restriction at the same parameter.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [RCLike F] [MeasurableSpace F] {N : ℕ} {B : BlockShape N} {π : Blocks F B}
  {w : Equiv.Perm (Fin B.length)} {S : ParameterSystem F} {a : Fˣ}

set_option maxHeartbeats 2800000 in
private theorem normalized_cleared_eq_of_same_parameters
    (ds : Fin B.length → List S.Param)
    {P R P₀ R₀ : MeromorphicFamily π (permutedBlocks w π) id (permutedParameter w)}
    (hP₀ : IsUnnormalizedPresentation (S.selfDualMeasure a) w π P₀)
    (hR₀ : IsUnnormalizedPresentation (S.selfDualMeasure a) w π R₀)
    (hP : ∀ t, (normalizingNumerator S w ds t * P₀.den t) • P.num t =
      (P.den t * normalizingDenominator S w ds a t) • P₀.num t)
    (hR : ∀ t, (normalizingNumerator S w ds t * R₀.den t) • R.num t =
      (R.den t * normalizingDenominator S w ds a t) • R₀.num t)
    (hα : ∃ t, normalizingNumerator S w ds t ≠ 0) :
    ∀ t, R.den t • P.num t = P.den t • R.num t := by
  let α := normalizingNumerator S w ds
  let β := normalizingDenominator S w ds a
  have hDiff := normalizingNumerator_differentiable w ds
  have hp := hDiff.mul R.den_differentiable
  have hr := hDiff.mul P.den_differentiable
  have h (t : Fin B.length → ℂ) :
      (R₀.den t * (P₀.den t * (α t * R.den t))) • P.num t =
        (R₀.den t * (P₀.den t * (α t * P.den t))) • R.num t := by
    calc
      _ = (R₀.den t * R.den t) • ((α t * P₀.den t) • P.num t) := by
        simp only [smul_smul]
        congr 1
        ring
      _ = (R₀.den t * R.den t) • ((P.den t * β t) • P₀.num t) := by rw [hP]
      _ = (R.den t * P.den t * β t) • (R₀.den t • P₀.num t) := by
        simp only [smul_smul]
        congr 1
        ring
      _ = (R.den t * P.den t * β t) • (P₀.den t • R₀.num t) := by
        rw [unnormalizedPresentations_cleared_eq hP₀ hR₀]
      _ = (P₀.den t * P.den t) • ((R.den t * β t) • R₀.num t) := by
        simp only [smul_smul]
        congr 1
        ring
      _ = (P₀.den t * P.den t) • ((α t * R₀.den t) • R.num t) := by rw [hR]
      _ = _ := by
        simp only [smul_smul]
        congr 1
        ring
  have h₁ := P.weighted_num_eq_of_den_smul_eq R R₀
    (P₀.den_differentiable.mul hp) (P₀.den_differentiable.mul hr)
    (fun t => by
      simp only [smul_smul]
      exact h t)
  have h₂ := P.weighted_num_eq_of_den_smul_eq R P₀ hp hr
    (fun t => by
      simp only [smul_smul]
      exact h₁ t)
  refine P.weighted_num_eq_of_nonempty_open R R.den_differentiable P.den_differentiable
    (isOpen_ne_fun hDiff.continuous continuous_const) hα (fun t ht => ?_)
  apply smul_right_injective _ (show α t ≠ 0 from ht)
  simp only [smul_smul]
  exact h₂ t

omit [MeasurableSpace F] in
set_option maxHeartbeats 2300000 in
private theorem restricted_value_eq_of_cleared {ι : Type} [Fintype ι]
    {P R : MeromorphicFamily π (permutedBlocks w π) id (permutedParameter w)}
    {θ : (ι → ℂ) → Fin B.length → ℂ}
    {Q : MeromorphicFamily π (permutedBlocks w π) θ (fun y => permutedParameter w (θ y))}
    (hθ : Differentiable ℂ θ) (hRes : IsRestrictionOf θ R Q)
    (hCleared : ∀ t, R.den t • P.num t = P.den t • R.num t)
    (s : ι → ℂ) (hPreg : P.IsRegularAt (θ s)) (hQreg : Q.IsRegularAt s) :
    Q.value s = P.value (θ s) := by
  let P' := P.pullback θ hθ ⟨s, hPreg⟩
  let R' := R.pullback θ hθ hRes.2.1.nonempty
  have h (v : ι → ℂ) : P'.den v • Q.num v = Q.den v • P'.num v := by
    refine Q.weighted_num_eq_of_den_smul_eq P' R' P'.den_differentiable Q.den_differentiable
      (fun u => ?_) v
    change R.den (θ u) • (P.den (θ u) • Q.num u) = R.den (θ u) • (Q.den u • P.num (θ u))
    rw [smul_comm (R.den (θ u)) (P.den (θ u)), hRes.2.2,
      smul_comm (P.den (θ u)) (Q.den u), ← hCleared, smul_comm (Q.den u) (R.den (θ u))]
  have hp : P'.den s ≠ 0 := hPreg
  have hq : Q.den s ≠ 0 := hQreg
  calc
    Q.value s = (P'.den s)⁻¹ • ((Q.den s)⁻¹ • (P'.den s • Q.num s)) := by
      rw [smul_comm (Q.den s)⁻¹ (P'.den s), inv_smul_smul₀ hp]
      rfl
    _ = (P'.den s)⁻¹ • ((Q.den s)⁻¹ • (Q.den s • P'.num s)) := by rw [h]
    _ = P.value (θ s) := by rw [inv_smul_smul₀ hq]; rfl

set_option maxHeartbeats 2600000 in
/-- On discrete series inducing data, any regular presentation of the
restriction has the value of every regular ambient presentation at the
corresponding parameter. -/
def DiscreteSeriesRestrictedValueFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (π i) t) →
    ∀ (w : Equiv.Perm (Fin B.length)) (ι : Type) [Fintype ι]
      (θ : (ι → ℂ) → Fin B.length → ℂ)
      (P : MeromorphicFamily π (permutedBlocks w π) id (permutedParameter w))
      (Q : MeromorphicFamily π (permutedBlocks w π) θ (fun u => permutedParameter (B := B) w (θ u))),
      Differentiable ℂ θ → IsNormalizedPresentation (B := B) S a w π P →
        IsRestrictedPresentation (IsNormalizedPresentation (B := B) S a w π) θ Q →
        ∀ s, P.IsRegularAt (θ s) → Q.IsRegularAt s → Q.value s = P.value (θ s)

set_option maxHeartbeats 3400000 in
private theorem discreteSeriesRestrictedValueFor_of_singletons (S : ParameterSystem F)
    (hSing : ∀ {d : ℕ} (b : Block F d), b.IsIrreducibleAdmissible →
      (∃ t : ℝ, IsDiscreteSeriesBlock S b t) →
      ∃ δ : S.Param, S.exponentRe δ = 0 ∧ ∀ es, S.IsParameter b es → es = [δ])
    (hNum : ∀ {l : ℕ} (w : Equiv.Perm (Fin l)) (es : Fin l → List S.Param) (t : Fin l → ℂ),
      (∀ j δ, δ ∈ es j → S.exponentRe δ = 0) →
      (∀ ij ∈ permutationInversions l w, 0 ≤ (t ij.1 - t ij.2).re) →
      normalizingNumerator S w es t ≠ 0) : DiscreteSeriesRestrictedValueFor F S := by
  intro a N B π hπ w ι _ θ P Q hθ hP hQ s hPreg hQreg
  obtain ⟨R, hR, hRes⟩ := hQ
  obtain ⟨dP, P₀, hParP, hP₀, hNormP⟩ := hP
  obtain ⟨dR, R₀, hParR, hR₀, hNormR⟩ := hR
  choose δ hZero hList using fun i => hSing (π i) (hπ i).1 (hπ i).2
  let ds (i : Fin B.length) := [δ i]
  rw [show dP = ds from funext fun i => hList i (dP i) (hParP i)] at hNormP
  rw [show dR = ds from funext fun i => hList i (dR i) (hParR i)] at hNormR
  have hα : ∃ t, normalizingNumerator S w ds t ≠ 0 := by
    refine ⟨fun i => ((-(i.val : ℝ)) : ℂ), hNum w ds _ (fun j p hp => ?_) (fun ij hij => ?_)⟩
    · obtain rfl := List.mem_singleton.mp hp
      exact hZero j
    · have hlt : ij.1 < ij.2 := ((mem_permutationInversions_iff _ _ _).mp hij).1
      have h : (ij.1.val : ℝ) ≤ (ij.2.val : ℝ) := by exact_mod_cast hlt.le
      rw [Complex.sub_re]
      exact sub_nonneg.mpr (neg_le_neg h)
  exact restricted_value_eq_of_cleared hθ hRes
    (normalized_cleared_eq_of_same_parameters ds hP₀ hR₀ hNormP hNormR hα) s hPreg hQreg

/-- Agreement of regular ambient and restricted discrete series values over
the two archimedean fields. -/
def DiscreteSeriesRestrictedValueStatement : Prop :=
  DiscreteSeriesRestrictedValueFor ℝ realParameterSystem ∧
    DiscreteSeriesRestrictedValueFor ℂ complexParameterSystem

theorem discreteSeriesRestrictedValue : DiscreteSeriesRestrictedValueStatement := by
  constructor
  · refine discreteSeriesRestrictedValueFor_of_singletons realParameterSystem ?_
      (fun w es t h => (realNormalizingFactors_ne_zero_of_tempered w es t h).1)
    intro d b hb h
    obtain ⟨_, δ, hδ, hUnitary, _⟩ := h
    refine ⟨δ, hUnitary.1, fun es he => List.perm_singleton.mp
      (realLanglandsParameter_perm_of_tempered hb hδ he (fun x hx => ?_)).symm⟩
    obtain rfl := List.mem_singleton.mp hx
    exact hUnitary.1
  · refine discreteSeriesRestrictedValueFor_of_singletons complexParameterSystem ?_
      (fun w es t h => (complexNormalizingFactors_ne_zero_of_tempered w es t h).1)
    intro d b hb h
    obtain ⟨_, δ, hδ, hUnitary, _⟩ := h
    exact ⟨δ, hUnitary, fun es he => List.perm_singleton.mp (complexLanglandsParameter_perm hb he hδ)⟩

end Langlands.NormalizedIntertwining.Archimedean
