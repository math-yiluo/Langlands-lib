import Langlands.Representation.RealReductive.InductionRepresentation
import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthStatement
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-! # The algebraic subrepresentation statement for a minimal parabolic -/

open Module

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The split part of a minimal pair is maximal abelian among subspaces of
the dagger-fixed part of the Lie algebra. -/
def ParabolicPair.IsMinimal (P : ParabolicPair R) : Prop :=
  ∀ X ∈ R.lieAlgebra, R.dagger X = X →
    (∀ H ∈ P.splitPart, H * X = X * H) → X ∈ P.splitPart

/-- The inducing data for a minimal principal series consist of an irreducible
finite-dimensional unitary representation of the zero Levi and a complex exponent. -/
structure MinimalPrincipalSeriesData (P : ParabolicPair R) where
  inducing : HilbertRepresentation.{v, w} P.zeroLeviSubgroup
  exponent : P.ComplexDual
  irreducible : inducing.IsIrreducible
  unitary : inducing.IsUnitary
  finiteDimensional : FiniteDimensional ℂ inducing.Space

namespace MinimalPrincipalSeriesData

variable {P : ParabolicPair R} (d : MinimalPrincipalSeriesData.{u, v, w} P)

/-- The normalized principal series on its completed compact picture, with the
Hilbert topology viewed as a Fréchet topology. -/
noncomputable def frechetRepresentation : FrechetRepresentation.{v, max v w} G :=
  HilbertRepresentation.toFrechet
    { Space := P.normalizedInductionSpace d.inducing d.exponent
      action := P.normalizedInductionRep d.inducing d.exponent
      continuous_action :=
        P.isContinuousRepresentation_normalizedInductionRep d.inducing d.exponent }

/-- The compact and differentiated actions on the smooth compact-finite vectors
of the indicated principal series. -/
structure HarishChandraModule where
  compactAction : Representation ℂ R.maximalCompact
    (harishChandraSpace R d.frechetRepresentation)
  lieAction : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ
    (harishChandraSpace R d.frechetRepresentation)
  isHarishChandraModule :
    IsHarishChandraModuleOf R d.frechetRepresentation compactAction lieAction

/-- Regard the smooth compact-finite module as a module for the Harish-Chandra pair. -/
noncomputable def HarishChandraModule.toGKModule {d : MinimalPrincipalSeriesData.{u, v, w} P}
    (Y : d.HarishChandraModule) : GKModule.{u, v, max v w} R :=
  GKModule.ofRepresentation d.frechetRepresentation Y.compactAction Y.lieAction
    Y.isHarishChandraModule

end MinimalPrincipalSeriesData

/-- In inner type, an irreducible algebraic `(𝔤_ℂ, K)`-module at a specified
infinitesimal character embeds in the Harish-Chandra module of a principal
series for a fixed minimal parabolic. -/
def AlgebraicMinimalPrincipalSeriesSubrepresentationStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ (P : ParabolicPair R), P.IsMinimal →
    ∀ (X : GKModule.{u, v, w} R), X.IsIrreducible →
      ∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
        HasSpecifiedInfinitesimalCharacter R X.lieAction χ →
        ∃ (d : MinimalPrincipalSeriesData.{u, v, w'} P) (Y : d.HarishChandraModule)
          (f : X.Space →ₗ[ℂ] Y.toGKModule.Space),
          X.IsIntertwiner Y.toGKModule f ∧ Function.Injective f

end Langlands.RealReductive
