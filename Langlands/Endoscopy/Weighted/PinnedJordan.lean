import Langlands.Endoscopy.Weighted.ChartTopology
import Langlands.Endoscopy.Weighted.JordanSupport

/-! # Rational Jordan factors in a pinned chart -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology ValuativeRel
open scoped CategoryTheory.MonObj SemidirectProduct

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.GaloisPointComparison CharZeroLocalField
  Langlands.AlgebraicGeometry.PointTopology

universe u v w

/-- The subgroup over the extension contains the correction, is stable under the
pinned automorphism, and cuts out the indicated rational subgroup. -/
def HasChartSubgroup {F : Type u} [Field F] (E : Type u) [Field E] [Algebra F E]
    (G : GroupScheme (Spec (CommRingCat.of F)))
    (α : MulAut (rationalPoints (baseChanged F E G)))
    (t : rationalPoints (baseChanged F E G)) (K : Subgroup (rationalPoints G)) : Prop :=
  ∃ J : Subgroup (rationalPoints (baseChanged F E G)), t ∈ J ∧ (∀ y ∈ J, α y ∈ J) ∧
    J.comap (rationalExtend F E G) = K

/-- Rational decomposition, restriction in the same chart, and the twisted unit test. -/
def PinnedJordanStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [(valuation F).HasExtension (valuation E)] [IsModuleTopology F E]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom],
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : IsAffine (baseChanged F E G).X.left := isAffine_of_isAffineHom (baseChanged F E G).X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    letI : TopologicalSpace (rationalPoints (baseChanged F E G)) :=
      rationalPointTopology E (baseChanged F E G).X
    ∀ {C : Type w} [Group C] [TopologicalSpace C] [DiscreteTopology C]
      (φ : C →* MulAut (rationalPoints (baseChanged F E G))), (∀ c, Continuous (φ c)) →
      ∀ {X : Type v} (B : TwistedSpace (rationalPoints G) X) (o : X)
        (t : rationalPoints (baseChanged F E G)) (θ : C) (a b : ℕ),
        IsPinnedChart E G φ B o t θ (residueChar F) a b →
        let j := twistedChart E G φ B o t θ
        let R := IsTwistedJordan (residueChar F) B j
        let S := HasChartSubgroup E G (φ θ) t
        (∀ δ, IsCompactElement (j δ) → ∃ η₀ u, R δ η₀ u) ∧
        (∀ δ η₀ u, R δ η₀ u →
          (∀ η₀' u', R δ η₀' u' → η₀ = η₀' ∧ u = u') ∧
          (∀ g, R (B.conj g δ) (B.conj g η₀) (g⁻¹ * u * g)) ∧
          (∀ g, g ∈ B.centralizer δ ↔ g ∈ B.centralizer η₀ ∧ Commute g u) ∧
          (∀ K, S K → IsClosed (K : Set (rationalPoints G)) → (B.chart o).symm δ ∈ K →
            u ∈ K ∧ (B.chart o).symm η₀ ∈ K) ∧
          (∀ U : TwistedUnit B, U.test B η₀ ≠ 0 → ∀ x,
            (U.test B (B.conj x δ) ≠ 0 ↔ x⁻¹ * B.ad η₀ x ∈ U.K ∧ x⁻¹ * u * x ∈ U.K) ∧
            (x ∈ B.centralizer η₀ → U.test B (B.conj x δ) =
              (U.K : Set (rationalPoints G)).indicator (fun _ => (1 : ℂ)) (x⁻¹ * u * x)))) ∧
        ∀ U : TwistedUnit B, U.origin = o → S U.K →
          ∀ δ, U.test B δ ≠ 0 → IsCompactElement (j δ) ∧
            ∀ η₀ u, R δ η₀ u → u ∈ U.K ∧ U.test B η₀ ≠ 0

end Langlands.Endoscopy.Weighted
