import Langlands.Representation.Shahidi.LeviLocalCoefficientPadic
import Langlands.Representation.Shahidi.LeviJacquetTruncation

/-!
# Local coefficients as identities of stabilized functionals

The pointwise version uses a map already known to compute the weak integral.
This keeps the identity applicable to intertwining maps obtained by transport.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {m n : ℕ}

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
private local instance : MeasurableSpace F.Carrier := borel _

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)
  (ψ : UnitaryAdditiveCharacter F.Carrier)
  (μ μJ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier))
  (μJ' : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier))
  (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ) (s : ℂ)

local notation "T" => F.canonicalTopologicalData
local notation "hm" => Nat.add_one_pos m
local notation "hn" => Nat.add_one_pos n
local notation "Source" => PadicField.TopologicalData.ShahidiSourceSpace T hm hn s π₁ π₂
local notation "Target" => PadicField.TopologicalData.ShahidiTargetSpace T hm hn s π₁ π₂
local notation "sourceEval" => PadicField.TopologicalData.shahidiSourceEval T hm hn s π₁ π₂
local notation "targetEval" => PadicField.TopologicalData.shahidiTargetEval T hm hn s π₁ π₂

set_option maxHeartbeats 1500000 in
/-- Once the weak integral and the two stabilized forms are identified,
the coefficient equation calculates the pullback of the target form. -/
theorem satisfiesLeviLocalCoefficientEquation_iff_forms
    (h₁ : IsSmooth π₁) (h₂ : IsSmooth π₂)
    (J : Source →ₗ[ℂ] ℂ) (J' : Target →ₗ[ℂ] ℂ)
    (hJ : (T).IsLeviSourceJacquetFunctional s π₁ π₂ ψ ℓ₁ ℓ₂ μJ J)
    (hJ' : (T).IsLeviTargetJacquetFunctional s π₁ π₂ ψ ℓ₁ ℓ₂ μJ' J')
    (f : Source) (g : Target)
    (hA : HasIntertwiningIntegral (m + 1) (n + 1) (pairRepresentation hm hn π₁ π₂)
      μ (sourceEval f) (fun x => pairFlip.symm (targetEval g x)))
    (c : ℂ) :
    SatisfiesLeviLocalCoefficientEquation m n ψ (pairRepresentation hm hn π₁ π₂)
      (pairFunctional ℓ₁ ℓ₂) (pairFunctional ℓ₁ ℓ₂) μ μJ μJ' (sourceEval f) c ↔
      c ≠ 0 ∧ c * J' g = J f := by
  let := (T).leviTopologicalGroup (twoBlocks (m + 1) (n + 1) hm hn)
  have htarget : HasLeviSwappedJacquetIntegral m n ψ (pairFunctional ℓ₁ ℓ₂) μJ'
      (fun x => pairFlip.symm (targetEval g x)) (J' g) := by
    have h := hJ' g
    unfold HasLeviSwappedJacquetIntegral at h ⊢
    rw [swappedJacquetIntegrand_pairFlip_symm m n ψ ℓ₁ ℓ₂ (targetEval g)]
    exact h
  rw [satisfiesLeviLocalCoefficientEquation_iff_mul]
  constructor
  · rintro ⟨hc, A, z, z', hA', hsrc, htgt, h⟩
    obtain rfl := hA'.unique ((T).leviCompactOpenCofinal _)
      (isSmooth_pairRepresentation hm hn h₁ h₂) hA
    have hs := HasActionStableIntegral.unique
      (leviJacquet_commonAdmissibleTruncations F (n + 1) (m + 1)) hsrc (hJ f)
    have ht := HasActionStableIntegral.unique
      (leviJacquet_commonAdmissibleTruncations F (m + 1) (n + 1)) htgt htarget
    exact ⟨hc, (congrArg (c * ·) ht.symm).trans (h.trans hs)⟩
  · rintro ⟨hc, h⟩
    exact ⟨hc, _, J f, J' g, hA, hJ f, htarget, h⟩

end Langlands.Shahidi
