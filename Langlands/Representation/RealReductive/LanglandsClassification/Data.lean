import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.LeviGroup
import Langlands.Representation.RealReductive.Tempered
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-!
# Langlands data and quotients

Open-chamber inducing data and their irreducible Harish-Chandra quotients.
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The inducing representation is irreducible and tempered for the reductive group `M`. -/
def IsIrreducibleTemperedInducingRepresentation (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) : Prop :=
  σ.IsIrreducible ∧
    (letI : MeasurableSpace P.zeroLevi.zeroGroup := borel _
     letI : BorelSpace P.zeroLevi.zeroGroup := ⟨rfl⟩
     ∃ μ : Measure P.zeroLevi.zeroGroup, μ.IsHaarMeasure ∧ IsTempered P.zeroLevi σ μ)

/-- Langlands data have irreducible tempered inducing representation and real part of
the exponent in the open positive chamber. -/
def IsLanglandsData (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual) : Prop :=
  IsIrreducibleTemperedInducingRepresentation P σ ∧ ν ∈ P.positiveConeTranslate 0

/-- The irreducible module `Y` is a quotient of the Harish-Chandra module of normalized
induction. The source actions are the actions of that Hilbert representation. -/
def IsLanglandsQuotient (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual) (Y : GKModule.{u, v, max v w} R) : Prop :=
  let π := P.normalizedInduction σ ν
  Y.IsIrreducible ∧
  ∃ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet))
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet))
    (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ),
    let X := GKModule.ofRepresentation π.toFrechet ρ dπ h
    ∃ q : X.Space →ₗ[ℂ] Y.Space, X.IsIntertwiner Y q ∧ Function.Surjective q

end Langlands.RealReductive
