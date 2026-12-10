import Langlands.Representation.RealReductive.LanglandsClassification.Data

/-!
# Open-chamber coefficient limit

The normalized coefficient of induction from irreducible tempered data has
a limit along every ray in the open chamber, as in Borel–Wallach IV.4.4(1).
-/

noncomputable section

namespace Langlands.RealReductive

open Filter MeasureTheory Topology
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Normalize opposite Haar measure relative to probability Haar measure on `K`.
The limit of the normalized induced coefficient is the scalar opposite
integral against the value of the test section at the identity. -/
def TemperedOppositeCoefficientLimitStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsInnerType →
  ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual),
    IsLanglandsData P σ ν →
    let π := P.normalizedInduction σ ν
    let N := P.coverNbar (MonoidHom.id G)
    letI : MeasurableSpace N := borel N
    let density := fun n : N =>
      Real.exp (-2 * P.rho (P.splitCoord (P.inducingLevi (P.inducingPart (n : G)))))
    ∃ μ : Measure N, μ.IsHaarMeasure ∧ (∫ n : N, density n ∂μ) = 1 ∧
      ∀ (F₁ F₂ : P.normalizedInductionSmooth σ ν),
        P.normalizedInductionEmbed σ ν F₁ ∈ harishChandraSpace R π.toFrechet →
        P.normalizedInductionEmbed σ ν F₂ ∈ harishChandraSpace R π.toFrechet →
        ∀ (m : P.zeroLeviSubgroup) (H : P.splitPart), (∀ α ∈ P.positiveRoots, 0 < α H) →
          let coefficient := fun n : N => ⟪F₂.val 1, F₁.val ((m : G)⁻¹ * (n : G))⟫_ℂ
          Integrable coefficient μ ∧
            Tendsto
              (fun t : ℝ => Complex.exp ((P.rho (t • H) : ℂ) - ν (t • H)) *
                ⟪P.normalizedInductionEmbed σ ν F₂,
                  π.action ((P.splitPartExp (t • H) : G) * (m : G))
                    (P.normalizedInductionEmbed σ ν F₁)⟫_ℂ)
              atTop (𝓝 (∫ n : N, coefficient n ∂μ))

end Langlands.RealReductive
