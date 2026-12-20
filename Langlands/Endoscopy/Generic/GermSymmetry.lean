import Langlands.Endoscopy.Generic.GermTest
import Langlands.Endoscopy.Generic.OuterExpansion

/-! # Symmetries of local character germs -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis Filter

universe g i v o k

/-- The inverse chart intertwines the two actions near the identity. The Lie
algebra map is an isometry preserving each regular orbital distribution. -/
def GermModel.Symmetry {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {ψ : UnitaryAdditiveCharacter F}
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    {I : Type i} {π : CharacterFamily.{g,i,v} G I} {O : Type o} [Fintype O]
    (A : GermModel.{g,i,v,o,k} ψ μ π O) (c : G ≃ₜ* G) : Prop :=
  ∃ E : A.Y ≃L[F] A.Y,
    (∀ᶠ x in 𝓝 (1 : G), E.symm (A.e.symm x) = A.e.symm (c.symm x)) ∧
    (∀ x y, A.β (E x) (E y) = A.β x y) ∧
    ∀ r f, A.D.regular r (Hecke.TestFunction.pullback E.symm.toHomeomorph f) = A.D.regular r f

/-- One action on tests works for every choice of contracting charts. -/
def GermSymmetryStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {ψ : UnitaryAdditiveCharacter F}
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    {I : Type i} {π : CharacterFamily.{g,i,v} G I} {O : Type o} [Fintype O]
    (A : GermModel.{g,i,v,o,k} ψ μ π O) (c : G ≃ₜ* G), A.Symmetry c →
    ∃ τ : SchwartzBruhat A.Y →ₗ[ℂ] SchwartzBruhat A.Y,
      ∀ t C, A.Scaled t C → OuterCompatible (A.expansion t C) c τ

end Langlands.Endoscopy.Generic
