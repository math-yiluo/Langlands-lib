import Langlands.Representation.RealReductive.ChamberPointRayNormalization
import Langlands.Representation.RealReductive.FaceRayLeadingCoefficient
import Langlands.Representation.RealReductive.FaceRayZeroLeviCompactBifinite
import Langlands.Representation.RealReductive.FaceRayZeroLeviExpansion
import Langlands.Representation.RealReductive.MaximalZeroTemperedFace
import Langlands.Representation.RealReductive.ZeroLeviExponentMajorant

/-! # A nonzero leading face coefficient with transverse decay exponents -/

open Filter Polynomial

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- From a nonempty compact-bifinite chamber expansion with nonpositive leading
exponents and compatible face expansions, extract a nonzero compact-bifinite
coefficient on a zero Levi. Its transverse chamber exponents have a common
strictly negative majorant away from the origin. -/
def TemperedFaceCoefficientStatement : Prop :=
  ∀ (P₀ : ParabolicPair R) (hmin : P₀.IsMinimal) (f : G → ℂ),
    IsKBifiniteFunction R f →
    ∀ E₀ : CoefficientExpansion P₀ (R.maximalCompact × R.maximalCompact),
      E₀.IsChamberExpansion f → E₀.HasFiniteLeadingExponents → E₀.exponents.Nonempty →
      (∀ ν ∈ E₀.leadingExponents, ∀ T ∈ P₀.closedPositiveChamber, (ν T).re ≤ 0) →
      (∀ (P : ParabolicPair R) (h : P₀.StandardFace P),
        ∃ E : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact),
          E.IsFaceExpansion f ∧ E.HasFiniteLeadingExponents ∧ E.IsRegrouping h E₀) →
      ∃ H₀ : P₀.splitPart,
        let P := P₀.chamberPointParabolic hmin H₀
        ∃ (h : P₀.StandardFace P)
          (E : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact))
          (H : P.splitPart), E.IsFaceExpansion f ∧ E.HasFiniteLeadingExponents ∧
          E.IsRegrouping h E₀ ∧ H ∈ P.openPositiveChamber ∧
          (∀ ν ∈ E.exponents, ∀ U ∈ P.openPositiveChamber, (ν U).re ≤ 0) ∧
          let B := E.neutralExponents H
          B.Finite ∧ Set.InjOn (fun ν : P.ComplexDual => ν H) B ∧
          ∃ (μ : B) (d : ℕ), (∀ U : P.splitPart, (μ.val U).re = 0) ∧
            (∀ a, ∀ ν ∈ B, (E.rayPolynomial ν a H).natDegree ≤ d) ∧
            ∃ k₁ k₂ : R.maximalCompact,
              let F (m : P.zeroLeviSubgroup) := (E.rayPolynomial μ.val (k₁, m, k₂) H).coeff d
              F ≠ 0 ∧ IsKBifiniteFunction P.zeroLevi F ∧
              let Q := P₀.zeroLeviMinimalPair P hmin h.splitPart_le
              ∃ (E_M : CoefficientExpansion Q
                  (P.zeroLevi.maximalCompact × P.zeroLevi.maximalCompact))
                (lam : Module.Dual ℝ Q.splitPart),
                E_M.IsChamberExpansion F ∧
                (∀ T ∈ Q.closedPositiveChamber, T ≠ 0 → lam T < 0) ∧
                ∀ η ∈ E_M.exponents, ∀ T ∈ Q.closedPositiveChamber, (η T).re ≤ lam T

set_option maxHeartbeats 600000 in
theorem exists_temperedFaceCoefficient : TemperedFaceCoefficientStatement (R := R) := by
  intro P₀ hmin f hK E₀ hch hfin₀ hne hnonpos hfaces
  obtain ⟨H₀, h, hstrict, hfaceBounds⟩ :=
    exists_maximalZeroTemperedFace P₀ hmin E₀ hfin₀ hne hnonpos
  let P := P₀.chamberPointParabolic hmin H₀
  have hH₀ : H₀ ∈ P₀.closedPositiveChamber := h.regular_mem
  obtain ⟨E, hface, hfin, hreg⟩ := hfaces P h
  obtain ⟨hle, ν, hν, hνzero⟩ := hfaceBounds E hreg
  obtain ⟨H, hH, hB, hsep, μ, d, ⟨k₁, m₀, k₂⟩, hnonzero, hdegrees⟩ :=
    E.exists_faceRayLeadingCoefficient hfin hle ⟨ν, hν, hνzero _⟩
  have hμzero (U : P.splitPart) : (μ.val U).re = 0 :=
    P.realPart_eq_zero_of_mem_openPositiveChamber (hle μ.val μ.property.1) hH μ.property.2 U
  have hlead (ν : P.ComplexDual) (hν : ν ∈ E.leadingExponents) : (ν H).re ≤ 0 :=
    hle ν hν.1 H hH
  let F (m : P.zeroLeviSubgroup) := (E.rayPolynomial μ.val (k₁, m, k₂) H).coeff d
  obtain ⟨L, hLK, _, hL⟩ := faceRayZeroLeviCompactBifinite E f hface hfin hK
    hH hB (fun _ hν => hν.2) hsep hlead (fun _ hν => hν) μ d fun a ν hν => hdegrees ν hν a
  have hFK : IsKBifiniteFunction P.zeroLevi F := by
    let g : compactTranslateSpace R f :=
      ⟨biTranslate (k₁ : G) (k₂ : G) f,
        biTranslate_mem_compactTranslateSpace f (k₁, k₂) (mem_compactTranslateSpace f)⟩
    have he : L g = F := funext (hL k₁ k₂)
    rw [← he]
    exact hLK g
  let Q := P₀.zeroLeviMinimalPair P hmin h.splitPart_le
  let ι := zeroLeviSplitInclusion hmin h
  let pr := P₀.zeroLeviSplitProjection P hmin h.splitPart_le
  have hproj (T : Q.splitPart) : P.splitProj (ι T : 𝔸) = 0 :=
    LinearMap.mem_ker.mp T.property.2
  have hpr (T : Q.splitPart) : pr (ι T) = T := by
    apply Subtype.ext
    change (T : 𝔸) - P.splitProj T = T
    rw [show P.splitProj (T : 𝔸) = 0 from hproj T, sub_zero]
  have hρ (U : P.splitPart) : P₀.rho (h.inclusion U) = P.rho U :=
    P₀.chamberPointRho hmin H₀ hH₀ U
  have hρM (T : Q.splitPart) : P₀.rho (ι T) = Q.rho T := by
    have hr := ParabolicPair.zeroLeviRho P₀ hmin H₀ hH₀ (ι T) (hproj T)
    change P₀.rho (ι T) = Q.rho (pr (ι T)) at hr
    rwa [hpr] at hr
  have hopen (T : Q.splitPart) (hT : T ∈ Q.openPositiveChamber) :
      ∀ᶠ r : ℝ in atTop, h.inclusion (r • H) + ι T ∈ P₀.openPositiveChamber := by
    apply P₀.eventually_chamberPoint_affineRay hmin hH₀ hH
    intro α hα hz
    obtain ⟨β, hβ, he⟩ :=
      (P₀.zeroLeviMinimalPositiveRoots P hmin h.splitPart_le α).mp ⟨hα, hz⟩
    rw [← he, LinearMap.comp_apply, hpr]
    exact hT β hβ
  obtain ⟨E_M, hEM, hfiber⟩ := faceRayZeroLeviExpansion hmin h E₀ E f hch hreg hface hfin
    H hH (hρ H) hρM hopen hB (fun _ hν => hν.2) hsep hlead (fun _ hν => hν)
    μ d (fun a ν hν => hdegrees ν hν a) k₁ k₂
  obtain ⟨lam, hlam, hmajorant⟩ := exists_zeroLeviExponentMajorant P₀ hmin H₀ hH₀ E₀ hfin₀
    (fun ν hν => hnonpos ν hν H₀ hH₀) (fun ν hν => hstrict ν hν.1)
  refine ⟨H₀, h, E, H, hface, hfin, hreg, hH, hle, hB, hsep, μ, d, hμzero,
    fun a ν hν => hdegrees ν hν a, k₁, k₂, ?_, hFK, E_M, lam, hEM, hlam, ?_⟩
  · intro hF
    exact hnonzero (congrFun hF m₀)
  · intro η hη T hT
    obtain ⟨ξ, hξ, hrest, hηeval⟩ := hfiber η hη
    have hξzero : (ξ H₀).re = 0 := by
      change (h.restrictExponent ξ P.regularElement).re = 0
      rw [hrest]
      exact hμzero _
    rw [hηeval]
    exact hmajorant ξ hξ hξzero T hT

end Langlands.RealReductive.CoefficientExpansion
