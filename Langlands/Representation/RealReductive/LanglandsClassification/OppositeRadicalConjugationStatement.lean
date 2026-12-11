import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeIntertwiningStatement

/-!
# Conjugation of the opposite radical by the Levi factor

Conjugation by an element `z` of `Z_G(A) = M A` maps the opposite unipotent radical `N̄` to
itself and multiplies each Haar measure of `N̄` by `exp (2 ρ (H(z)))`, where `H(z)` is the
`𝔞`-coordinate of `z` (Wallach 1988, proofs of Lemmas 5.3.2 and 5.3.3, printed pp. 145–146).
-/

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For every Haar measure `μ` on `N̄` and every `z ∈ Z_G(A)`, conjugation `n ↦ z⁻¹ n z` is a
homeomorphism of `N̄` whose image measure is `exp (-2 ρ (H(z))) μ`. -/
def OppositeRadicalConjugationStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ P : ParabolicPair R,
    let N := P.coverNbar (MonoidHom.id G)
    letI : MeasurableSpace N := borel N
    ∀ μ : Measure N, μ.IsHaarMeasure →
      ∀ z : P.leviSubgroup, ∃ c : N ≃ₜ N,
        (∀ n : N, (c n : G) = (z : G)⁻¹ * n * z) ∧
          Measure.map c μ = ENNReal.ofReal (Real.exp (-2 * P.rho (P.splitCoord z))) • μ

end Langlands.RealReductive
