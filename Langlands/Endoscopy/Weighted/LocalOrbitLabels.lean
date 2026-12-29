import Langlands.Endoscopy.Weighted.RationalOrbitCompact

/-! # Geometric labels for the integral cells of a local Lie family -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard InvariantCut GMFamily MeasureTheory MulAction
open StableOrbit QuotientIntegration ActionOrbital Plancherel
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer
open scoped ValuativeRel RationalLie CategoryTheory.MonObj ENNReal
universe u v w r s
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 16000

namespace LocalLieFamily
attribute [local instance] actualDescentPointTop descentPointGroup actualDescentLieTop
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
    (x : RegularParameter π ρ S) {G J : Type r} [Group G] [CommGroup J] {B : LangSubgroup G}
    {Y : Type s} [MulAction G Y]
    (P : B.RationalChart J (U.family.data x) (U.localCompact x).toSubgroup Y)

/-- A rational class and a cell in its unit orbital integral. -/
abbrev OrbitCell := Σ c : LeviClasses (U.y x), U.IntegralCosets x c

/-- The orbit list for the local integral test, with the class and cell
indices of the chamber integral. -/
def geometricOrbits : B.LocalOrbits J (U.OrbitCell x) := P.orbits

theorem geometricOrbits_twist (i : U.OrbitCell x) :
    (U.geometricOrbits x P).twist i = P.twist i.1 := rfl

/-- Stabilizer used when taking products of the local orbit lists. -/
def geometricLevel (i : U.OrbitCell x) : Subgroup J :=
  (stabilizer G ((U.geometricOrbits x P).rep i)).comap P.embed

variable (hs : U.Standard)

/-- Use the distinguished class to specify the common compact. -/
def geometricCompact : Subgroup J :=
  P.transportedCompact (U.normalizedCosets x (U.distinguished x) hs)

theorem geometricCompact_le : U.geometricCompact x P hs ≤ P.rationalCenter :=
  P.transportedCompact_le _

variable [TopologicalSpace G] [IsTopologicalGroup G]
  (he : Topology.IsEmbedding P.extend) (hr : ∀ g, B.frob g = g → g ∈ P.extend.range)

include he hr in
theorem geometricCompact_eq (c : LeviClasses (U.y x)) : U.geometricCompact x P hs =
    (U.normalizedCosets x c hs).T.map (P.conjugate c) :=
  P.transportedCompact_eq he hr _ _

include he hr in
theorem geometricLevel_le (i : U.OrbitCell x) :
    U.geometricLevel x P i ≤ U.geometricCompact x P hs := by
  rw [U.geometricCompact_eq x P hs he hr i.1]
  exact P.sampleLevel_le (U.normalizedCosets x i.1 hs) rfl i.2.val.out

/-- Label the geometric quotient by the labels of the actual integral. -/
def geometricLabels (χ : LeviClasses (U.y x) → ℂ) (i : U.OrbitCell x) :
    (U.localLabels x χ hs).X i.1 i.2 ≃
    (U.geometricCompact x P hs ⧸ (U.geometricLevel x P i).subgroupOf (U.geometricCompact x P hs)) := by
  rw [U.geometricCompact_eq x P hs he hr i.1]
  exact P.compactEquiv (U.normalizedCosets x i.1 hs) rfl he.injective i.2.val.out

include he hr in
theorem geometric_volume (χ : LeviClasses (U.y x) → ℂ) (i : U.OrbitCell x) :
    (U.localBlock x χ).ν i.1 ((U.localCells x χ).region i.1 i.2) =
      ((U.geometricLevel x P i).relIndex (U.geometricCompact x P hs) : ℝ≥0∞) := by
  rw [(U.localLabels x χ hs).volume, Nat.card_congr (U.geometricLabels x P hs he hr χ i)]
  rfl

include he hr in
theorem geometric_index_ne_zero (i : U.OrbitCell x) :
    (U.geometricLevel x P i).relIndex (U.geometricCompact x P hs) ≠ 0 := by
  rw [U.geometricCompact_eq x P hs he hr i.1]
  exact P.sampleLevel_index_ne_zero (U.normalizedCosets x i.1 hs) rfl he.injective i.2.val.out

end LocalLieFamily
end Langlands.Endoscopy.Weighted
