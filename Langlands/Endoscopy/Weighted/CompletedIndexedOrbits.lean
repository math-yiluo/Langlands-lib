import Langlands.Endoscopy.Weighted.CompletedOrbitLabels
import Langlands.Endoscopy.Weighted.CyclicOrbitLabels

/-! # Ordinary Lie cells over a closed point of arbitrary degree -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open GeometricLie LocalDuality GroupTheory Ngo.Counting Nonstandard Representation
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion BaseChange.Unitary ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer
open scoped CategoryTheory.MonObj ValuativeRel RationalLie GeometricLie ENNReal

universe u v w
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false



namespace LocalLieFamily.OrdinaryChart
attribute [local instance] upperAffine actualDescentPointTop descentPointGroup actualDescentLieTop
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    {b : RegularParameter π ρ S} {X : ToralPoint D (SeparableClosure F)}
    (A : OrdinaryChart U b X)
    (Fr : Gal(SeparableClosure F/F))
    (hFr : LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F])

local notation "L" => CompletedField F
local notation "G₁" => baseChanged F L (LocalLevi.G C)
local notation "τ" => completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
private local instance : IsAffine (baseChanged F (CompletedField F) C.G).X.left :=
  isAffine_of_isAffineHom (baseChanged F (CompletedField F) C.G).X.hom
private local instance : TopologicalSpace (rationalPoints (baseChanged F (CompletedField F) C.G)) :=
  rationalPointTopology (CompletedField F) (baseChanged F (CompletedField F) C.G).X
private local instance : IsTopologicalGroup (rationalPoints (baseChanged F (CompletedField F) C.G)) := by
  have : LocallyOfFiniteType (G₁).X.hom := by
    change LocallyOfFiniteType (Limits.pullback.snd C.G.X.hom (baseMap F L))
    infer_instance
  exact rationalPoint_isTopologicalGroup L G₁

private local instance : Smooth C.B.group.X.hom := C.smooth
private local instance : ConnectedSpace (integralSpecialFibre F C.B.group).X.left := C.special.connectedSpace

/-- The ordinary local Lie chart as an indexed orbit list for the return Frobenius. -/
def indexedOrbits : (LangSubgroup.completed C.B Fr hFr).IndexedOrbits (upperPoints L A.T)
    (U.OrbitCell b) (torusAction F (SeparableClosure F) A.T).Coinvariants where
  orbits := A.completedOrbits Fr hFr
  action := A.torusFrob Fr
  compat := A.completedOrbits_frob Fr hFr
  value i := A.index i.1
  compare := A.twistEquiv Fr hFr
  sign := A.completedOrbits_index Fr hFr

variable (n : ℕ)

/-- The geometric factors over a place of degree `n+1` with their combined integral test. -/
def indexedCycleTest : ((A.indexedOrbits Fr hFr).cycle n).orbits.GeometricTest :=
  (A.indexedOrbits Fr hFr).cycleTest n (A.completedTest Fr hFr)

/-- The common compact on the geometric cycle. -/
def cycleCompact : Subgroup (Fin (n+1) → upperPoints L A.T) :=
  (completedCompact A.T).map (CyclicTwists.diagonal n)

theorem indexedCycle_level_le (hs : U.Standard) (i : U.OrbitCell b) :
    ((A.indexedOrbits Fr hFr).cycle n).level i ≤ A.cycleCompact n :=
  (A.indexedOrbits Fr hFr).level_cycle_le n i (A.completedLevel_le Fr hFr hs i)

/-- The geometric labels for the whole cycle are indexed by one copy of the ordinary labels. -/
def indexedCycleLabels (hs : U.Standard) (χ : LeviClasses (U.y b) → ℂ) (i : U.OrbitCell b) :
    (U.localLabels b χ hs).X i.1 i.2 ≃
      (A.cycleCompact n ⧸ (((A.indexedOrbits Fr hFr).cycle n).level i).subgroupOf (A.cycleCompact n)) :=
  (A.completedLabels Fr hFr hs χ i).trans
    ((A.indexedOrbits Fr hFr).cycleLabels n (completedCompact A.T) i)

theorem indexedCycle_volume (hs : U.Standard) (χ : LeviClasses (U.y b) → ℂ) (i : U.OrbitCell b) :
    (U.localBlock b χ).ν i.1 ((U.localCells b χ).region i.1 i.2) =
      ((((A.indexedOrbits Fr hFr).cycle n).level i).relIndex (A.cycleCompact n) : ℝ≥0∞) := by
  rw [(U.localLabels b χ hs).volume, Nat.card_congr (A.indexedCycleLabels Fr hFr n hs χ i)]
  rfl

theorem indexedCycle_index_ne_zero (hs : U.Standard) (i : U.OrbitCell b) :
    (((A.indexedOrbits Fr hFr).cycle n).level i).relIndex (A.cycleCompact n) ≠ 0 := by
  rw [cycleCompact, LangSubgroup.IndexedOrbits.level_cycle_index,
    ← U.geometricCompact_eq_completed b A.ambient A.ambient_represents Fr hFr A.ambient_maximal hs]
  let T := U.completedTransport b A.ambient A.ambient_represents
  exact U.geometric_index_ne_zero b (T.chart Fr hFr) hs (T.embedding Fr hFr) (T.descends Fr hFr) i

theorem indexedCycle_value (i : U.OrbitCell b) :
    ((A.indexedOrbits Fr hFr).cycle n).value i = A.index i.1 := rfl

end LocalLieFamily.OrdinaryChart
end Langlands.Endoscopy.Weighted
