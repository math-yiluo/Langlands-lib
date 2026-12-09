import Langlands.Representation.RealReductive.Vogan.CompactTypes
import Langlands.Representation.RealReductive.Vogan.PrincipalSeries

/-! # The standard module and its refined summands

Induce the principal series and each of its summands cohomologically from
the same θ-stable parabolic. The orbit relation on the lowest compact types
is transported from co-occurrence of fine types in the inducing summands.
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean HarishChandraPair

universe u v w w' i j k

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace VoganCharacterData

variable (γ : VoganCharacterData R)

/-- Cohomological standard induction with representatives `labels` of
`A(γ)`. The orbit of each label determines the summand `summand a` that
contains it. Co-occurrence in the inducing modules describes the orbit
relation of Vogan (1981), Theorem 4.4.10. -/
def IsRefinedStandardDecompositionWithLabels {ι : Type i} [Fintype ι] {Λ : Type j}
    (X : ModuleRep.{v, u, w} R.harishChandraPair)
    (pieces : ι → ModuleRep.{v, u, w'} R.harishChandraPair)
    (labels : Λ → VoganCompactType.{u, v, k} R) (summand : Λ → ι) : Prop :=
  Finite Λ ∧
  ∃ (Q : VoganThetaParabolic R) (P : ParabolicPair Q.levi.group)
    (δ : P.zeroLeviSubgroup →* ℂˣ) (ν : P.ComplexDual)
    (W : ModuleRep.{v, u, max u v w w'} Q.levi.group.harishChandraPair)
    (inducingPieces : ι → ModuleRep.{v, u, max u v w w'} Q.levi.group.harishChandraPair)
    (transfer : VoganCompactTransfer Q γ.cartan)
    (fine : Λ → VoganCompactType.{u, v, 0} Q.levi.group)
    (orbits : Setoid Λ) (index : Quotient orbits ≃ ι),
    γ.IsInducingPrincipalSeriesDecomposition Q P δ ν W inducingPieces ∧
    Q.IsStandardInduction W X ∧
    (∀ a, Q.IsStandardInduction (inducingPieces a) (pieces a)) ∧
    IsPairModuleDirectSum X pieces ∧
    (∀ a, γ.IsFineCompactLabel Q P δ ν (fine a) ∧ transfer.IsTransfer (fine a) (labels a)) ∧
    (∀ μ : VoganCompactType.{u, v, 0} Q.levi.group,
      γ.IsFineCompactLabel Q P δ ν μ → ∃ a, (fine a).IsEquivalent μ) ∧
    (∀ a b, (fine a).IsEquivalent (fine b) → a = b) ∧
    (∀ a b, (labels a).IsEquivalent (labels b) → a = b) ∧
    (∀ a b, orbits.r a b ↔
      ∃ s, (fine a).OccursIn (inducingPieces s) ∧ (fine b).OccursIn (inducingPieces s)) ∧
    (∀ a, summand a = index (Quotient.mk orbits a)) ∧
    (∀ a s, (fine a).OccursIn (inducingPieces s) ↔ summand a = s) ∧
    (∀ a, (labels a).OccursOnceIn X) ∧
    (∀ a s, (labels a).OccursIn (pieces s) ↔ summand a = s) ∧
    (∀ a, (labels a).OccursOnceIn (pieces (summand a)))

/-- The standard module `X(γ)` and the finite family of refined standard
summands, indexed by the orbits of the transferred compact types. -/
def IsRefinedStandardDecomposition {ι : Type i} [Fintype ι]
    (X : ModuleRep.{v, u, w} R.harishChandraPair)
    (pieces : ι → ModuleRep.{v, u, w'} R.harishChandraPair) : Prop :=
  ∃ (Λ : Type) (labels : Λ → VoganCompactType.{u, v, 0} R) (summand : Λ → ι),
    γ.IsRefinedStandardDecompositionWithLabels X pieces labels summand

/-- The refined standard module `X(γ)(π)` is the summand assigned to the
orbit of the compact type `π`. -/
def IsRefinedStandardSummand (π : VoganCompactType.{u, v, k} R)
    (Y : ModuleRep.{v, u, w} R.harishChandraPair) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Λ : Type)
    (X : ModuleRep.{v, u, w} R.harishChandraPair)
    (pieces : ι → ModuleRep.{v, u, w} R.harishChandraPair)
    (labels : Λ → VoganCompactType.{u, v, 0} R) (summand : Λ → ι) (a : Λ),
    γ.IsRefinedStandardDecompositionWithLabels X pieces labels summand ∧
    π.IsEquivalent (labels a) ∧ Y.IsEquivalent (pieces (summand a))

/-- Compare a module and finite family to the cohomological construction
by an index bijection and equivalences of pair modules. -/
def MatchesRefinedStandardDecomposition {ι : Type i} [Fintype ι]
    (Y : ModuleRep.{v, u, w} R.harishChandraPair)
    (pieces : ι → ModuleRep.{v, u, w'} R.harishChandraPair) : Prop :=
  ∃ (J : Type i) (_ : Fintype J) (e : J ≃ ι)
    (X : ModuleRep.{v, u, w} R.harishChandraPair)
    (refined : J → ModuleRep.{v, u, w'} R.harishChandraPair),
    γ.IsRefinedStandardDecomposition X refined ∧
    X.IsEquivalent Y ∧ ∀ a, (refined a).IsEquivalent (pieces (e a))

end VoganCharacterData

end Langlands.RealReductive
