import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactFamilyRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedStrictTransfer

/-! # Composition of regular archimedean presentations -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {π : Blocks F B}
  {σ τ : Equiv.Perm (Fin B.length)}

set_option backward.isDefEq.respectTransparency false in
/-- Composition of two meromorphic families in permutation order. The numerator is
the composition on the compact picture and the denominator is the product. -/
def MeromorphicFamily.compPermuted
    (P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (Q : MeromorphicFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) τ))
    (hadm : ∀ i, IsAdmissibleGKModule ((permutedBlocks σ π) i).gkRep)
    {s : Fin B.length → ℂ} (hPs : P.IsRegularAt s)
    (hQs : Q.IsRegularAt (permutedParameter σ s)) :
    MeromorphicFamily π (permutedBlocks (τ * σ) π) id (permutedParameter (τ * σ)) := by
  let R : inducedKFinite π 0 →ₗ[ℂ] CompactChart F B := compactRestriction
  have hR : Function.Injective R := compactRestriction_injective (π := π) 0
  let retract := LinearMap.exists_leftInverse_of_injective R (LinearMap.ker_eq_bot.mpr hR)
  let L : CompactChart F B →ₗ[ℂ] inducedKFinite π 0 := Classical.choose retract
  have hL (f : inducedKFinite π 0) : L (R f) = f :=
    LinearMap.congr_fun (Classical.choose_spec retract) f
  have hσ : Differentiable ℂ (permutedParameter (B := B) σ) :=
    differentiable_pi.2 fun i => differentiable_apply (σ.symm i)
  refine {
    den := fun t => P.den t * Q.den (permutedParameter σ t)
    den_differentiable := P.den_differentiable.mul (Q.den_differentiable.comp hσ)
    den_ne_zero := ⟨s, mul_ne_zero hPs hQs⟩
    num := fun t => HarishChandraPair.coefficientIntertwinersComp (P.num t)
      (Q.num (permutedParameter σ t))
    chartNumerator := fun t =>
      (Q.chartNumerator (permutedParameter σ t)).comp ((P.chartNumerator t).comp (R.comp L))
    chartNumerator_differentiable := ?_
    chart := ?_ }
  · intro φ k m
    exact P.differentiable_comp_chartNumerator B Q hadm hσ (L φ) k m
  · intro t f
    have hf : R (L (compactRestriction f)) = compactRestriction f := by
      have h := compactRestriction_changeExponents B π t 0 f
      change R (changeExponents B π t 0 f) = compactRestriction f at h
      rw [← h, hL]
    change compactRestriction ((Q.num (permutedParameter σ t)).1 ((P.num t).1 f)) =
      Q.chartNumerator (permutedParameter σ t) (P.chartNumerator t (R (L (compactRestriction f))))
    rw [Q.chart]
    exact congrArg (Q.chartNumerator (permutedParameter σ t))
      ((P.chart t f).trans (congrArg (P.chartNumerator t) hf.symm))

variable [MeasurableSpace F] {S : ParameterSystem F} {a : Fˣ}

/-- A family with the same cleared values as a normalized presentation is itself
a normalized presentation, provided the epsilon factors are entire. -/
theorem isNormalizedPresentation_of_cleared_eq
    {P R : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hR : IsNormalizedPresentation S a σ π R)
    (h : ∀ t, R.den t • P.num t = P.den t • R.num t) :
    IsNormalizedPresentation S a σ π P := by
  obtain ⟨ds, U, hds, hU, hRU⟩ := hR
  refine ⟨ds, U, hds, hU, ?_⟩
  apply P.weighted_num_eq_of_den_smul_eq U R
    ((normalizingNumerator_differentiable σ ds).mul U.den_differentiable)
    (P.den_differentiable.mul (normalizingDenominator_differentiable σ ds a hε))
  intro t
  calc
    R.den t • ((normalizingNumerator S σ ds t * U.den t) • P.num t) =
        (normalizingNumerator S σ ds t * U.den t) • (R.den t • P.num t) :=
      smul_comm _ _ _
    _ = (normalizingNumerator S σ ds t * U.den t) • (P.den t • R.num t) := by rw [h]
    _ = P.den t • ((normalizingNumerator S σ ds t * U.den t) • R.num t) :=
      smul_comm _ _ _
    _ = P.den t • ((R.den t * normalizingDenominator S σ ds a t) • U.num t) := by rw [hRU]
    _ = R.den t • ((P.den t * normalizingDenominator S σ ds a t) • U.num t) := by
      rw [← smul_smul, ← smul_smul, smul_comm (P.den t) (R.den t)]

set_option backward.isDefEq.respectTransparency false in
/-- The product is holomorphic where both factors are holomorphic, given the normalized
cocycle and a meromorphic presentation of the product. -/
theorem normalizedHolomorphicAt_mul
    (hcoc : NormalizedCocycleFor F S)
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) {s : Fin B.length → ℂ}
    (hP : IsNormalizedHolomorphicAt S a σ π s)
    (hQ : IsNormalizedHolomorphicAt S a (B := permutedShape B σ) τ
      (permutedBlocks σ π) (permutedParameter σ s))
    (hR : ∃ R, IsNormalizedPresentation S a (τ * σ) π R) :
    IsNormalizedHolomorphicAt S a (τ * σ) π s := by
  obtain ⟨P, hP, hPs⟩ := hP
  obtain ⟨Q, hQ, hQs⟩ := hQ
  obtain ⟨R, hR⟩ := hR
  let W := P.compPermuted Q (fun i => (hπ (σ⁻¹ i)).2) hPs hQs
  refine ⟨W, isNormalizedPresentation_of_cleared_eq hε hR ?_, mul_ne_zero hPs hQs⟩
  intro t
  exact Subtype.ext (hcoc a N B π hπ σ τ P Q R hP hQ hR t)

end Langlands.NormalizedIntertwining.Archimedean
