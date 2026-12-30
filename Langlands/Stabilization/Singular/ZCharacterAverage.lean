import Langlands.Stabilization.Singular.ZOrbitProjection
import Langlands.TraceFormula.Ordinary.CompactCentralLift

/-! # Character averaging and choice of a lift -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.TraceFormula.Ordinary
open scoped CategoryTheory.MonObj CompactlySupported
namespace Langlands.Stabilization.Singular
open Global GroupScheme Elliptic
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
universe u

/-- Averaging with the inverse character on the adelic kernel gives that
character's equivariance. A character trivial on the rational kernel makes
the resulting orbital integral independent of rational lifts of the point. -/
def ZCharacterAverageStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (Z : CommGroupScheme (Spec (CommRingCat.of F)))
    (H G : GroupScheme (Spec (CommRingCat.of F))) (i : Z.toGrp ⟶ H) (p : H ⟶ G)
    (h : IsZExtension i p),
    letI : IsAffineHom H.X.hom := h.source_reductive.isAffineHom
    letI : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
    letI : IsAffineHom G.X.hom := h.target_reductive.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    let π := (AdelicGroupPoints.map F H G p).toMonoidHom
    let K := π.ker
    let δ := extendSection F H (Adeles F)
    ∀ [MeasurableSpace (AdelicGroupPoints F H)] [BorelSpace (AdelicGroupPoints F H)]
      (dz : Measure K) [dz.IsHaarMeasure] [dz.IsMulRightInvariant],
      (∀ g : C_c(AdelicGroupPoints F G, ℂ), ∃ f : C_c(AdelicGroupPoints F H, ℂ),
        CentralLift.project dz 1 f = g ∘ π) ∧
      ∀ χ : K →* Circle, Continuous χ →
        let P := CentralLift.project dz χ⁻¹
        Set.range P = (continuousTestSubmodule K χ⁻¹ : Set _) ∧
        ∀ f : C_c(AdelicGroupPoints F H, ℂ),
          (∀ a, Integrable (fun z : K => f (z.val * a) * (χ z : ℂ)⁻¹) dz ∧
            P f a = ∫ z : K, f (z.val * a) * (χ z : ℂ)⁻¹ ∂dz) ∧
          (∀ z : K, ∀ a, P f (z.val * a) = (χ z : ℂ) * P f a) ∧
          ∀ (a b : AdelicGroupPoints F H) (hab : π a = π b),
            let I := Subgroup.centralizer ({a} : Set (AdelicGroupPoints F H))
            let z : K := ⟨b * a⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, ← hab, mul_inv_cancel]⟩
            I = Subgroup.centralizer ({b} : Set (AdelicGroupPoints F H)) ∧
            ∀ hI : I ≤ Subgroup.centralizer ({b} : Set (AdelicGroupPoints F H)),
              let Φ := Local.conjugationOrbit a (H := I) le_rfl (P f)
              let Ψ := Local.conjugationOrbit b (H := I) hI (P f)
              Ψ = (χ z : ℂ) • Φ ∧
              ∀ [MeasurableSpace (LeftQuotient I)] [BorelSpace (LeftQuotient I)]
                (ν : Measure (LeftQuotient I)),
                (∫ t, Ψ t ∂ν) = (χ z : ℂ) * ∫ t, Φ t ∂ν ∧
                ((∀ w : K, w.val ∈ Set.range δ → χ w = 1) → a ∈ Set.range δ → b ∈ Set.range δ →
                  (∫ t, Ψ t ∂ν) = ∫ t, Φ t ∂ν)

end Langlands.Stabilization.Singular
