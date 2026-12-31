import Langlands.Endoscopy.Weighted.CompletedOrbitCompact
import Langlands.Endoscopy.Weighted.CompletedTwistQuotient

/-! # Labels and twists of ordinary cells over the completed field -/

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

local notation "R" => completedTransport U b (ambient A) (ambient_represents A)
local notation "Q" => CompletedTransport.chart R Fr hFr

/-- The completed orbit list indexed by the integral cells in the ordinary chart. -/
def completedOrbits : (LangSubgroup.completed C.B Fr hFr).LocalOrbits
    (upperPoints L A.T) (U.OrbitCell b) := U.geometricOrbits b Q

/-- The integral test on the full quotient of the completed group. -/
def completedTest : (A.completedOrbits Fr hFr).GeometricTest := (R).geometricTest Fr hFr

theorem completedOrbits_frob (a : upperPoints L A.T) :
    (LangSubgroup.completed C.B Fr hFr).frob ((A.completedOrbits Fr hFr).embed a) =
    (A.completedOrbits Fr hFr).embed (A.torusFrob Fr a) :=
  upperMap_conjugate L A.ambient τ a

theorem completedOrbits_index (i : U.OrbitCell b) :
    A.twistEquiv Fr hFr (GroupTheory.twistClass (A.torusFrob Fr)
      ((A.completedOrbits Fr hFr).twist i)) = (Multiplicative.ofAdd (A.index i.1))⁻¹ :=
  A.twistEquiv_defect Fr hFr i.1

/-- The preimage of the stabilizer of the chosen representative. -/
def completedLevel (i : U.OrbitCell b) : Subgroup (upperPoints L A.T) :=
  (MulAction.stabilizer (rationalPoints G₁) ((A.completedOrbits Fr hFr).rep i)).comap
    (A.completedOrbits Fr hFr).embed

theorem completedLevel_le (hs : U.Standard) (i : U.OrbitCell b) :
    A.completedLevel Fr hFr i ≤ completedCompact A.T := by
  rw [← U.geometricCompact_eq_completed b A.ambient A.ambient_represents Fr hFr A.ambient_maximal hs]
  exact U.geometricLevel_le b Q hs ((R).embedding Fr hFr) ((R).descends Fr hFr) i

/-- The labels used in the ordinary count are the cosets of the completed cell stabilizer
in the image of the common norm kernel of the torus. -/
def completedLabels (hs : U.Standard) (χ : LeviClasses (U.y b) → ℂ) (i : U.OrbitCell b) :
    (U.localLabels b χ hs).X i.1 i.2 ≃
      (completedCompact A.T ⧸ (A.completedLevel Fr hFr i).subgroupOf (completedCompact A.T)) := by
  rw [← U.geometricCompact_eq_completed b A.ambient A.ambient_represents Fr hFr A.ambient_maximal hs]
  exact U.geometricLabels b Q hs ((R).embedding Fr hFr) ((R).descends Fr hFr) χ i

theorem completedLevel_volume (hs : U.Standard) (χ : LeviClasses (U.y b) → ℂ) (i : U.OrbitCell b) :
    (U.localBlock b χ).ν i.1 ((U.localCells b χ).region i.1 i.2) =
      ((A.completedLevel Fr hFr i).relIndex (completedCompact A.T) : ℝ≥0∞) :=
  U.completed_volume b A.ambient A.ambient_represents Fr hFr A.ambient_maximal hs χ i

end LocalLieFamily.OrdinaryChart
end Langlands.Endoscopy.Weighted
