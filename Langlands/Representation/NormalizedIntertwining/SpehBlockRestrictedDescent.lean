import Langlands.Representation.NormalizedIntertwining.PresentationChamberDescent

/-! Descent from a restricted refined presentation on a common chamber. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Polynomial

universe uF uV

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {B C : BlockShape N} {σ : Equiv.Perm (Fin B.length)} {τ : Equiv.Perm (Fin C.length)}
  {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
  {ρ : Blocks.{uF, max uF uV} F.canonicalTopologicalData C}
  {u : (Fin B.length → ℂ) → Fin C.length → ℂ}

local notation "T" => F.canonicalTopologicalData
local notation "π₁" => permutedBlocks σ π
local notation "ρ₁" => permutedBlocks τ ρ
local notation "u₁" => fun t => permutedParameter τ (u t)

private theorem RationalFamily.dense_regularSet
    {ι : Type} [Fintype ι] {θ : (ι → ℂ) → Fin B.length → ℂ}
    {η : (ι → ℂ) → Fin C.length → ℂ} (P : RationalFamily π ρ θ η) :
    Dense {t | P.IsRegularAt t} := by
  rw [dense_iff_inter_open]
  intro W hW hWne
  by_contra h
  obtain ⟨t₀, ht₀⟩ := hWne
  have hzero : P.denAt = fun _ => 0 :=
    (analyticOnNhd_regularEval _ _).eq_of_eventuallyEq analyticOnNhd_const
      (Filter.eventually_of_mem (hW.mem_nhds ht₀) (fun t ht => by
        by_contra hreg
        exact h ⟨t, ht, hreg⟩))
  obtain ⟨t, ht⟩ := P.den_ne_zero
  exact ht (congrFun hzero t)

section Values

set_option maxHeartbeats 1000000 in
private theorem normalizedValue_smul_eq
    {R R₀ : RationalFamily ρ (permutedBlocks τ ρ) id (permutedParameter τ)}
    {t : Fin C.length → ℂ} {a b : ℂ}
    (hR : R.IsRegularAt t) (hR₀ : R₀.IsRegularAt t)
    (h : (a * R₀.denAt t) • R.num t = (R.denAt t * b) • R₀.num t) :
    a • R.value t = b • R₀.value t := by
  change R.denAt t ≠ 0 at hR
  change R₀.denAt t ≠ 0 at hR₀
  apply smul_right_injective _ (mul_ne_zero hR hR₀)
  have hleft : R.denAt t * R₀.denAt t * (a * (R.denAt t)⁻¹) = a * R₀.denAt t := by
    calc
      _ = (R.denAt t * (R.denAt t)⁻¹) * (a * R₀.denAt t) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hR, one_mul]
  have hright : R.denAt t * R₀.denAt t * (b * (R₀.denAt t)⁻¹) = R.denAt t * b := by
    calc
      _ = (R₀.denAt t * (R₀.denAt t)⁻¹) * (R.denAt t * b) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hR₀, one_mul]
  simpa only [RationalFamily.value, smul_smul, hleft, hright] using h

set_option maxHeartbeats 1000000 in
private theorem restricted_value_eq
    {R : RationalFamily ρ (permutedBlocks τ ρ) id (permutedParameter τ)}
    {P : RationalFamily ρ (permutedBlocks τ ρ) u u₁}
    (hP : IsRestrictionOf u R P) {t : Fin B.length → ℂ}
    (hPt : P.IsRegularAt t) (hRt : R.IsRegularAt (u t)) :
    P.value t = R.value (u t) := by
  change P.denAt t ≠ 0 at hPt
  change R.denAt (u t) ≠ 0 at hRt
  apply smul_right_injective _ (mul_ne_zero hPt hRt)
  have hleft : P.denAt t * R.denAt (u t) * (P.denAt t)⁻¹ = R.denAt (u t) := by
    calc
      _ = (P.denAt t * (P.denAt t)⁻¹) * R.denAt (u t) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hPt, one_mul]
  have hright : P.denAt t * R.denAt (u t) * (R.denAt (u t))⁻¹ = P.denAt t := by
    rw [mul_assoc, mul_inv_cancel₀ hRt, mul_one]
  simpa only [RationalFamily.value, smul_smul, hleft, hright] using hP.2.2 t

set_option maxHeartbeats 1000000 in
private theorem restricted_composition_value_eq
    {P : RationalFamily ρ (permutedBlocks τ ρ) u u₁}
    {Q : RationalFamily π (permutedBlocks τ ρ) id u₁}
    {t : Fin B.length → ℂ} (E : InducedMap T B π t ρ (u t))
    (h : ∀ f g, P.denAt t • inducedEval («T» := T) (π := ρ₁) (s := u₁ t) (Q.num t f) g =
      Q.denAt t • inducedEval («T» := T) (π := ρ₁) (s := u₁ t) (P.num t (E f)) g)
    (hPt : P.IsRegularAt t) (hQt : Q.IsRegularAt t) :
    Q.value t = (P.value t).comp E := by
  change P.denAt t ≠ 0 at hPt
  change Q.denAt t ≠ 0 at hQt
  apply smul_right_injective _ (mul_ne_zero hQt hPt)
  have hleft : Q.denAt t * P.denAt t * (Q.denAt t)⁻¹ = P.denAt t := by
    calc
      _ = (Q.denAt t * (Q.denAt t)⁻¹) * P.denAt t := by ring
      _ = _ := by rw [mul_inv_cancel₀ hQt, one_mul]
  have hright : Q.denAt t * P.denAt t * (P.denAt t)⁻¹ = Q.denAt t := by
    rw [mul_assoc, mul_inv_cancel₀ hPt, mul_one]
  simp only [RationalFamily.value, Representation.IntertwiningMap.smul_comp,
    smul_smul, hleft, hright]
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  exact h f g

end Values

set_option maxHeartbeats 3500000 in
/-- Regularity and nonvanishing descend from the restricted normalized
refinement if the unnormalized integrals commute in a common chamber and
the normalizing factors there have the same numerator and denominator. -/
theorem normalizedHolomorphicAt_of_restrictedIntertwiningComparison
    {P₀ : RationalFamily π π₁ id (permutedParameter σ)}
    {R R₀ : RationalFamily ρ ρ₁ id (permutedParameter τ)}
    {P : RationalFamily ρ ρ₁ u u₁} (Q : RationalFamily π ρ₁ id u₁)
    {L : Fin B.length → Fin B.length → ℂ[X]} {e : Fin B.length → Fin B.length → ℂˣ × ℤ}
    (hL : IsInversionPairFactors F ψ ν σ π L e)
    (hP₀ : IsSelfDualUnnormalizedPresentation F ψ ν σ π P₀)
    {Lf : Fin C.length → Fin C.length → ℂ[X]} {ef : Fin C.length → Fin C.length → ℂˣ × ℤ}
    (hR : ∀ v, (normalizingNumerator T τ Lf v * R₀.denAt v) • R.num v =
      (R.denAt v * normalizingDenominator T τ Lf ef v) • R₀.num v)
    (hP : IsRestrictionOf u R P)
    (E : ∀ t, InducedMap T B π t ρ (u t))
    (D : ∀ t, InducedMap T (permutedShape B σ) π₁ (permutedParameter σ t) ρ₁ (u₁ t))
    (hQ : ∀ t f g, P.denAt t • inducedEval (Q.num t f) g =
      Q.denAt t • inducedEval (P.num t (E t f)) g)
    (Dchart : CompactChart T (permutedShape B σ) π₁ →ₗ[ℂ] CompactChart T (permutedShape C τ) ρ₁)
    (hD : ∀ t, Function.Injective (D t))
    (hDchart : ∀ t (v : induced T (permutedShape B σ) π₁ (permutedParameter σ t)),
      compactRestriction (D t v) = Dchart (compactRestriction v))
    {W : Set (Fin B.length → ℂ)} (hW : IsOpen W) (hWne : W.Nonempty)
    (hWcomp : ∀ t ∈ W, P₀.IsRegularAt t ∧ R₀.IsRegularAt (u t) ∧
      normalizingNumerator T σ L t ≠ 0 ∧
      normalizingNumerator T τ Lf (u t) = normalizingNumerator T σ L t ∧
      normalizingDenominator T τ Lf ef (u t) = normalizingDenominator T σ L e t ∧
      (D t).comp (P₀.value t) = (R₀.value (u t)).comp (E t))
    {s : Fin B.length → ℂ} (hs : Q.IsRegularAt s) (hQs : Q.value s ≠ 0) :
    IsNormalizedHolomorphicAt F ψ ν σ π s ∧
      ∀ A, IsNormalizedValue F ψ ν σ π s A → A ≠ 0 := by
  let V := W ∩ {t | R.IsRegularAt (u t)}
  have hRcontinuous : Continuous R.denAt := (analyticOnNhd_regularEval _ _).continuous
  have hV : IsOpen V := hW.inter (isOpen_ne_fun (hRcontinuous.comp hP.1) continuous_const)
  have hVne : V.Nonempty := dense_iff_inter_open.mp hP.2.1 W hW hWne
  let U := V ∩ {t | P.IsRegularAt t}
  have hPcontinuous : Continuous P.denAt := (analyticOnNhd_regularEval _ _).continuous
  have hU : IsOpen U := hV.inter (isOpen_ne_fun hPcontinuous continuous_const)
  have hUne : U.Nonempty := dense_iff_inter_open.mp P.dense_regularSet V hV hVne
  refine normalizedHolomorphicAt_of_chamberComparison hL hP₀ Q D Dchart hD hDchart hU hUne
    (fun t ht => ⟨(hWcomp t ht.1.1).1, (hWcomp t ht.1.1).2.2.1⟩) ?_ hs hQs
  intro t ht hQt
  obtain ⟨_, hR₀t, _, ha, hb, hM⟩ := hWcomp t ht.1.1
  have hQv := restricted_composition_value_eq (P := P) (Q := Q) (E t) (hQ t) ht.2 hQt
  have hPv := restricted_value_eq (P := P) (R := R) hP ht.2 ht.1.2
  have hRv := normalizedValue_smul_eq (R := R) (R₀ := R₀) ht.1.2 hR₀t (hR (u t))
  rw [hQv, hPv, ← ha, ← Representation.IntertwiningMap.smul_comp, hRv,
    Representation.IntertwiningMap.smul_comp, hb, ← hM]

end Langlands.NormalizedIntertwining
