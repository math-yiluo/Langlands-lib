import Langlands.Representation.RealReductive.InductionRepresentation

/-! # The normalized induced representation of a linear real reductive group

For a linear real reductive group `R : RealReductiveGroup 𝔸 G`, a parabolic pair `P` of `R`, a
Hilbert representation `σ` of `M = ⁰Z_G(A)` and `ν ∈ 𝔞*_ℂ`, the module `Induction` defines the
Hilbert space `normalizedInductionSpace P σ ν` of `Ind_{MAN}^G(σ ⊗ e^ν ⊗ 1)` (Knapp 1986,
Ch. VII, §1, (7.2), printed p. 168), the closure in `L²(K, σ.Space)` of the restrictions to `K`
of the smooth vectors. The module `InductionRepresentation` defines the bounded extension
`normalizedInductionRep P σ ν` of the left translation action `F ↦ F(g⁻¹ ·)` of `G` on the smooth
vectors and proves that it is jointly continuous. This module packages the two:

* `normalizedInduction P σ ν : HilbertRepresentation G`, the normalized induced representation,
  with space `normalizedInductionSpace P σ ν` and action `normalizedInductionRep P σ ν`, both by
  definition;
* `eq_normalizedInductionRep`: every homomorphism `G →* (space →L[ℂ] space)` that acts on the
  smooth vectors by left translation is `normalizedInductionRep P σ ν`, since the smooth vectors
  are dense.
-/

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

namespace ParabolicPair

variable (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
  (ν : P.ComplexDual)

/-- **The normalized induced representation** `Ind_{MAN}^G(σ ⊗ e^ν ⊗ 1)` (Knapp 1986, Ch. VII,
§1, (7.2), printed p. 168): the Hilbert space `normalizedInductionSpace P σ ν` with the jointly
continuous extension `normalizedInductionRep P σ ν` of the left translation action of `G` on the
smooth vectors. -/
def normalizedInduction : HilbertRepresentation.{v, max v w} G where
  Space := P.normalizedInductionSpace σ ν
  action := P.normalizedInductionRep σ ν
  continuous_action := P.isContinuousRepresentation_normalizedInductionRep σ ν

theorem normalizedInduction_space :
    (P.normalizedInduction σ ν).Space = P.normalizedInductionSpace σ ν :=
  rfl

theorem normalizedInduction_action :
    (P.normalizedInduction σ ν).action = P.normalizedInductionRep σ ν :=
  rfl

/-- The normalized induced representation acts on the smooth vectors by left translation. -/
theorem normalizedInduction_action_embed (g : G) (F : P.normalizedInductionSmooth σ ν) :
    (P.normalizedInduction σ ν).action g (P.normalizedInductionEmbed σ ν F) =
      P.normalizedInductionEmbed σ ν (P.normalizedInductionTranslation σ ν g F) :=
  P.normalizedInductionRep_embed σ ν g F

/-- **Uniqueness of the action**: a homomorphism from `G` to the bounded operators on
`normalizedInductionSpace P σ ν` that acts on the smooth vectors by left translation is
`normalizedInductionRep P σ ν`. -/
theorem eq_normalizedInductionRep
    (π : G →* (P.normalizedInductionSpace σ ν →L[ℂ] P.normalizedInductionSpace σ ν))
    (hπ : ∀ (g : G) (F : P.normalizedInductionSmooth σ ν),
      π g (P.normalizedInductionEmbed σ ν F) =
        P.normalizedInductionEmbed σ ν (P.normalizedInductionTranslation σ ν g F)) :
    π = P.normalizedInductionRep σ ν :=
  MonoidHom.ext fun g => P.ext_of_normalizedInductionEmbed σ ν fun F => by
    rw [hπ, normalizedInductionRep_embed]

end ParabolicPair

end Langlands.RealReductive
