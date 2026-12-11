import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeIntertwiningStatement

/-!
# Nonvanishing of the scalar opposite integral

For open-chamber Langlands data, some `K`-finite smooth vector of the normalized induction and
some `K ∩ M`-finite vector of the inducing space have a nonzero scalar integral over the
opposite radical (Wallach 1988, §5.3.1(2), printed pp. 144–145; Borel–Wallach 2000,
IV.4.4(2), printed p. 84).
-/

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory
open scoped InnerProductSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For an inner-type group, open-chamber Langlands data `(P, σ, ν)` and a Haar measure `μ` on
`N̄`, there are a smooth vector `F` of the normalized induction whose class is `K`-finite and a
`K ∩ M`-finite vector `z` with `∫_{N̄} ⟪z, F(n)⟫ dμ(n) ≠ 0`. -/
def TemperedOppositeNonvanishingStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsInnerType →
  ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual),
    IsLanglandsData P σ ν →
    let N := P.coverNbar (MonoidHom.id G)
    letI : MeasurableSpace N := borel N
    ∀ μ : Measure N, μ.IsHaarMeasure →
      ∃ (F : P.normalizedInductionSmooth σ ν) (z : σ.Space),
        P.normalizedInductionEmbed σ ν F ∈
            harishChandraSpace R (P.normalizedInduction σ ν).toFrechet ∧
          Langlands.Analysis.IsOrbitFinite (σ.action.comp P.zeroLevi.maximalCompact.subtype) z ∧
          ∫ n : N, ⟪z, F.val (n : G)⟫_ℂ ∂μ ≠ 0

end Langlands.RealReductive
