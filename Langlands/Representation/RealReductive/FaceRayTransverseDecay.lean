import Langlands.Representation.RealReductive.ChamberPointRayNormalization
import Langlands.Representation.RealReductive.FaceRayZeroLeviExpansion
import Langlands.Representation.RealReductive.RegroupedFaceSplitDerivative
import Langlands.Representation.RealReductive.ZeroLeviExponentMajorant
import Batteries.Tactic.OpenPrivate

/-! # The transverse expansion of an extracted neutral coefficient -/

noncomputable section

open Filter Module Polynomial

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

open private affineRayPolynomial_zero_left exists_transversePolynomial
  splitPartExp_zeroLeviSplitInclusion from Langlands.Representation.RealReductive.FaceRayZeroLeviExpansion
open private affineRayPolynomial_eq_zero_of_notMem_exponents from
  Langlands.Representation.RealReductive.RegroupedFaceSplitDerivative

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R)

/-- A neutral ray coefficient that intertwines the compact translates
has a transverse chamber expansion. Strict negativity on the neutral
fiber gives a strictly negative common majorant for its exponents. -/
def FaceRayTransverseDecayStatement : Prop :=
  ∀ (hmin : P₀.IsMinimal) {H₀ : P₀.splitPart} (hH₀ : H₀ ∈ P₀.closedPositiveChamber),
    let P := P₀.chamberPointParabolic hmin H₀
    let h := P₀.chamberPointStandardFace hmin hH₀
    let Q := P₀.zeroLeviMinimalPair P hmin h.splitPart_le
    ∀ (f : G → ℂ) (E₀ : CoefficientExpansion P₀ (R.maximalCompact × R.maximalCompact))
      (E : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact)),
      E₀.IsChamberExpansion f → E₀.HasFiniteLeadingExponents → E.IsRegrouping h E₀ →
      (∀ ν ∈ E₀.leadingExponents, (ν H₀).re ≤ 0) →
      (∀ ν ∈ E₀.leadingExponents, (ν H₀).re = 0 →
        ∀ T : P₀.splitPart, (∀ α ∈ P₀.positiveRoots, α H₀ = 0 → 0 ≤ α T) →
          (∃ α ∈ P₀.positiveRoots, α H₀ = 0 ∧ 0 < α T) → (ν T).re < 0) →
      ∀ (H : P.splitPart), H ∈ P.openPositiveChamber →
        ∀ (μ : P.ComplexDual), (∀ T : P.splitPart, (μ T).re = 0) →
          ∀ (d : ℕ) (k₁ k₂ : R.maximalCompact),
            let F (m : P.zeroLeviSubgroup) := (E.rayPolynomial μ (k₁, m, k₂) H).coeff d
            (∀ (a b : P.zeroLevi.maximalCompact) (m : P.zeroLeviSubgroup),
              (E.rayPolynomial μ (k₁ * P.zeroLeviCompactMap a, m, P.zeroLeviCompactMap b * k₂) H).coeff d =
                F ((a : P.zeroLeviSubgroup) * m * b)) →
            ∃ (E_M : CoefficientExpansion Q (P.zeroLevi.maximalCompact × P.zeroLevi.maximalCompact))
              (lam : Module.Dual ℝ Q.splitPart),
              E_M.IsChamberExpansion F ∧ (∀ T ∈ Q.closedPositiveChamber, T ≠ 0 → lam T < 0) ∧
              ∀ η ∈ E_M.exponents, ∀ T ∈ Q.closedPositiveChamber, (η T).re ≤ lam T

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
theorem faceRayTransverseDecay : FaceRayTransverseDecayStatement P₀ := by
  intro hmin H₀ hH₀ P h Q f E₀ E hch hfin hreg hle hstrict H hH μ hμ d k₁ k₂ F hcov
  let L := zeroLeviSplitInclusion hmin h
  let pr := P₀.zeroLeviSplitProjection P hmin h.splitPart_le
  have hproj (T : Q.splitPart) : P.splitProj (L T : 𝔸) = 0 :=
    LinearMap.mem_ker.mp T.property.2
  have hpr (T : Q.splitPart) : pr (L T) = T := by
    apply Subtype.ext
    change (T : 𝔸) - P.splitProj T = T
    rw [show P.splitProj (T : 𝔸) = 0 from hproj T, sub_zero]
  have hρ : P₀.rho (h.inclusion H) = P.rho H := P₀.chamberPointRho hmin H₀ hH₀ H
  have hρM (T : Q.splitPart) : P₀.rho (L T) = Q.rho T := by
    have hr := ParabolicPair.zeroLeviRho P₀ hmin H₀ hH₀ (L T) (hproj T)
    change P₀.rho (L T) = Q.rho (pr (L T)) at hr
    rwa [hpr] at hr
  have hopen (T : Q.splitPart) (hT : T ∈ Q.openPositiveChamber) :
      ∀ᶠ r : ℝ in atTop, h.inclusion (r • H) + L T ∈ P₀.openPositiveChamber := by
    apply P₀.eventually_chamberPoint_affineRay hmin hH₀ hH
    intro α hα hz
    obtain ⟨β, hβ, he⟩ :=
      (P₀.zeroLeviMinimalPositiveRoots P hmin h.splitPart_le α).mp ⟨hα, hz⟩
    rw [← he, LinearMap.comp_apply, hpr]
    exact hT β hβ
  let e := zeroLeviExponentFiberEquiv hmin h μ
  let k (a : P.zeroLevi.maximalCompact × P.zeroLevi.maximalCompact) :=
    (k₁ * P.zeroLeviCompactMap a.1, P.zeroLeviCompactMap a.2 * k₂)
  choose p hp hval using fun (η : Q.ComplexDual) a =>
    exists_transversePolynomial hmin h E₀ (e.symm η).val (k a) H d
  let E_M : CoefficientExpansion Q _ := ⟨p, E₀.degreeBound, hp⟩
  have hexp (η : Q.ComplexDual) (U : Q.splitPart) : η U = (e.symm η).val (L U) :=
    DFunLike.congr_fun (e.apply_symm_apply η).symm U
  have hpoly (η : Q.ComplexDual) a (U : Q.splitPart) :
      E_M.coefficient η a U =
        (E₀.affineRayPolynomial (e.symm η).val (k a) (L U) (h.inclusion H)).coeff d := hval η a U
  obtain ⟨lam, hlam, hmajorant⟩ :=
    exists_zeroLeviExponentMajorant P₀ hmin H₀ hH₀ E₀ hfin hle hstrict
  refine ⟨E_M, lam, ?_, hlam, ?_⟩
  · intro U hU a
    let m : P.zeroLeviSubgroup := Q.splitPartExp U
    have hterms := regroupedFaceRayCoefficients h E₀ E f hch hreg
      H (L U) hρ (LinearMap.mem_ker.mp U.property.2) (hopen U hU) (k a).1 (k a).2 m
      (splitPartExp_zeroLeviSplitInclusion hmin h U).symm μ d
    have hterm (η : Q.ComplexDual) :
        E_M.term η a U =
          Complex.exp ((e.symm η).val (L U) - (P₀.rho (L U) : ℂ)) *
            (E₀.affineRayPolynomial (e.symm η).val (k a) (L U) (h.inclusion H)).coeff d := by
      rw [term, hpoly, hexp η U, hρM U, mul_comm]
    refine ⟨by simpa only [hterm, Function.comp_def] using e.symm.summable_iff.mpr hterms.1, ?_⟩
    change HasSum (fun η => E_M.term η a U) (F ((a.1 : P.zeroLeviSubgroup) * m * a.2))
    rw [← hcov a.1 a.2 m, ← affineRayPolynomial_zero_left]
    simpa only [hterm, Function.comp_def] using e.symm.hasSum_iff.mpr hterms.2
  · intro η hη U hU
    let ξ := (e.symm η).val
    have hξ : ξ ∈ E₀.exponents := by
      obtain ⟨a, T, hT⟩ := hη
      by_contra hn
      apply hT
      rw [hpoly, affineRayPolynomial_eq_zero_of_notMem_exponents _ hn, coeff_zero]
    have hξ₀ : (ξ H₀).re = 0 := by
      change (h.restrictExponent ξ P.regularElement).re = 0
      rw [(e.symm η).property]
      exact hμ _
    rw [hexp η U]
    exact hmajorant ξ hξ hξ₀ U hU

end Langlands.RealReductive.CoefficientExpansion
