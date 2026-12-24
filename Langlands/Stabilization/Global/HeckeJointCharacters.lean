import Langlands.Stabilization.Global.HeckePartition
import Langlands.Stabilization.Spectral.IrreducibleCharacter
import Langlands.Stabilization.Spectral.OutsideLevels
import Langlands.TraceFormula.Ordinary.OutsideCommutativity
import Langlands.Global.AdelicL2FiniteVectorDensity

/-! # Joint characters on the visible discrete spectrum -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical InnerProductSpace Manifold ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Analysis Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.Ordinary
open Langlands.Stabilization.Spectral

namespace Langlands.Stabilization.Global

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] {S : Finset (FinitePlace F)}

/-- For a commutative outside algebra the two characters occur on the same
irreducible summand, as required by the partition of the spectrum. -/
theorem HeckeJoint.characters_of_commutative (J : HeckeJoint X S) (hG : IsConnectedReductive X.G)
    (hc : ∀ a b : LevelHeckeAlgebra ℂ J.K.subgroup, a * b = b * a) : J.Characters hG := by
  let ρ := canonicalL2RightAction F X.G centralSplitTorusCharacter.{0} hG
  have hu : ∀ g x, ‖ρ g x‖ = ‖x‖ := norm_canonicalL2RightAction hG
  have horb : ∀ x, Continuous fun g => ρ (ofInfinite F X.G g) x :=
    fun x => (continuous_canonicalL2RightAction_orbit hG x).comp (ofInfinite F X.G).continuous
  have hiso : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro g x y
    let A : _ →ₗᵢ[ℂ] _ := ⟨ρ g, hu g⟩
    exact A.inner_map_map x y
  have hclosed : IsClosed (awayPoints F X.G S : Set (AdelicGroupPoints F X.G)) := by
    rw [← awaySubgroup_eq_awayPoints]
    exact isClosed_awaySubgroup _ _ _
  let : LocallyCompactSpace (awayPoints F X.G S) := hclosed.locallyCompactSpace
  dsimp only [HeckeJoint.Characters]
  intro V hV hf
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
  obtain ⟨χ, hχ⟩ := exists_awayCharacter (awayPoints F X.G S) Measure.haar J.K ρ hiso
    (awayPoints_generates S) hc hV (by rw [J.level]; exact ⟨x, hx.1, hx0, hx.2⟩)
  have hs := (hasSphericalCharacter_iff_away _ J.K ρ χ V).mpr hχ
  rw [J.level] at hs
  exact ⟨irreducibleInfinitesimalCharacter J.twist.smooth hG ρ hu horb hV, χ, hV,
    ⟨x, hx.1, hx0, hx.2⟩, has_irreducibleInfinitesimalCharacter J.twist.smooth hG ρ hu horb hV, hs⟩

namespace HeckeDiscrete

variable (D : HeckeDiscrete X)

/-- Reconstruct the entire system of levels from the product at the initial set. -/
def adelicLevels : AdelicLevels F X.G :=
  AdelicLevels.ofOutside X.U.K X.U.compact (D.level X.V le_rfl).K (D.level X.V le_rfl).level

theorem subgroup_eq_away (J : HeckeJoint X S) :
    J.K.subgroup = (D.adelicLevels.away S).subgroup := by
  apply Subgroup.map_injective (awayPoints F X.G S).subtype_injective
  rw [J.level, D.adelicLevels.away_eq]
  rfl

/-- Local sphericality off `S` suffices for every joint datum at `S`. -/
theorem characters_of_sphericalOff (J : HeckeJoint X S)
    (h : OutsideAlgebra.SphericalOff D.adelicLevels S) : J.Characters D.reductive := by
  apply J.characters_of_commutative
  rw [D.subgroup_eq_away J]
  exact OutsideAlgebra.commutative D.adelicLevels S h

theorem finite_noncommutative :
    Set.Finite {p : FinitePlace F | ¬ ∀ a b : LevelHeckeAlgebra ℂ
      (OutsideAlgebra.localLevel D.adelicLevels p).subgroup, a * b = b * a} := by
  obtain ⟨T, hT⟩ := OutsideAlgebra.exists_sphericalOff D.adelicLevels D.reductive
  exact T.finite_toSet.subset fun p hp => by
    by_contra hn
    exact hp (hT p hn)

/-- Enlarge the initial set by exactly the places where the local Hecke
algebra for the chosen open compact subgroup fails to commute. -/
def exceptionalPlaces : Finset (FinitePlace F) :=
  X.V ∪ D.finite_noncommutative.toFinset

theorem subset_exceptionalPlaces : X.V ⊆ D.exceptionalPlaces :=
  Finset.subset_union_left

theorem sphericalOff_exceptionalPlaces : OutsideAlgebra.SphericalOff D.adelicLevels D.exceptionalPlaces := by
  intro p hp
  by_contra hn
  exact hp (Finset.mem_union_right _ (D.finite_noncommutative.mem_toFinset.mpr hn))

theorem characters (h : D.exceptionalPlaces ⊆ S) :
    (D.level S (D.subset_exceptionalPlaces.trans h)).Characters D.reductive :=
  D.characters_of_sphericalOff _
    (OutsideAlgebra.SphericalOff.mono _ D.sphericalOff_exceptionalPlaces h)

theorem characters_of_spherical (h : OutsideAlgebra.SphericalOff D.adelicLevels X.V) :
    ∀ T hT, (D.level T hT).Characters D.reductive :=
  fun _ hT => D.characters_of_sphericalOff _ (OutsideAlgebra.SphericalOff.mono _ h hT)

end HeckeDiscrete

end Langlands.Stabilization.Global
