import Langlands.HarmonicAnalysis.UnitConjugation.CentralNilpotentDensityReduction
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupDensityOffCentralNilpotentStatement

/-! # Removing the central nilpotent translates for subgroup orbital density -/

noncomputable section

namespace Langlands.HarmonicAnalysis

open MeasureTheory Module QuotientIntegration Set UnitConjugation

universe u v

/-- Density given regular subgroup orbital vanishing and annihilation by subgroup-invariant
distributions supported on individual central translates of the nilpotent cone. -/
def LieAlgebraSubgroupCentralNilpotentDensityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A],
    (∀ (B : Type v) [Ring B] [Algebra F B] [FiniteDimensional F B] [IsSemisimpleRing B],
      finrank F B < finrank F A → SubgroupRegularOrbitalDensityFor F (A := B)) →
    ∀ [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace Aˣ] [BorelSpace Aˣ],
      haveI := IsModuleTopology.isTopologicalRing F A
      ∀ (Γ : Subgroup Aˣ), IsOpen (Γ : Set Aˣ) → Γ.FiniteIndex → commutator Aˣ ≤ Γ →
        ∀ f : SchwartzBruhat A, RegularSubgroupOrbitalVanishing F Γ f →
          (∀ Z ∈ Subalgebra.center F A,
            ∀ S ∈ subgroupInvariantSupportedIn Γ {X : A | IsNilpotent (X - Z)}, S f = 0) →
          ∀ T : Distribution A, IsSubgroupConjugationInvariant Γ T → T f = 0

/-- The off-cone density assertion implies the central-translate variant for the same subgroups. -/
def LieAlgebraSubgroupCentralNilpotentDensityReductionStatement : Prop :=
  LieAlgebraSubgroupDensityOffCentralNilpotentStatement.{u, v} →
    LieAlgebraSubgroupCentralNilpotentDensityStatement.{u, v}

theorem lieAlgebraSubgroupCentralNilpotentDensityReduction :
    LieAlgebraSubgroupCentralNilpotentDensityReductionStatement.{u, v} := by
  intro hOff F _ _ _ _ _ A _ _ _ _ hIH _ _ _ _ Γ hΓ hIndex hComm f hf hnil T hT
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  let : T2Space A := t2Space_of_finiteDimensional F A
  let : Γ.Normal := Subgroup.Normal.of_commutator_le Aˣ hComm
  obtain ⟨g, hvan, heq⟩ := exists_test_vanishing_on_central_nilpotents_of_subgroup (F := F) hnil
  have hg : RegularSubgroupOrbitalVanishing F Γ g := by
    intro X hX _ _ μG _ μH _ _ ν hν hconv
    rw [← heq (subgroupOrbitalDistribution X Γ ν hconv)
      (subgroupOrbitalDistribution_isSubgroupConjugationInvariant X Γ hΓ ν hconv
        (fun u _ => hν.right_invariant u))]
    exact hf X hX μG μH ν hν hconv
  rw [heq T hT]
  exact hOff F A hIH Γ hΓ hIndex hComm g hg hvan T hT

end Langlands.HarmonicAnalysis
