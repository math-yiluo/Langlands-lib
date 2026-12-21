import Langlands.Ngo.Nonstandard.LiePicard
import Langlands.Analysis.Local.QuotientCompatibleScaling

/-! # Rescaling the centralizer measure in a stable Lie integral -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open scoped NNReal
open CategoryTheory AlgebraicGeometry MeasureTheory Topology MulAction
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.GaloisCocycle
open Langlands.GroupScheme.ActionStabilizer Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo.Nonstandard

open QuotientIntegration Endoscopy.ActionOrbital
open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit
universe u
variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
namespace ReductiveLieOrbit

attribute [local instance] fieldL algebraL galoisL topL ringL t2L RelativeVector.affine

variable {J : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffine J.X.left]
  [LocallyOfFiniteType J.X.hom] (d : ReductiveLieOrbit J)

local notation "R" => rationalPoints J.toGrp
local notation "B" => d.G.affinePoints (CommAlgCat.of k d.L)
local notation "X" => (cover k d.L ⟶ d.lie.X)
local notation "Γ" => (d.L ≃ₐ[k] d.L)
local notation "F" => (fixedGroup Γ B)
local notation "x" => (fixedSection d.L d.point)

private local instance : IsAffine d.G.X.left := by
  have := d.reductive.isAffineHom
  exact isAffine_of_isAffineHom d.G.X.hom
private local instance : LocallyOfFiniteType d.G.X.hom := by
  have := d.reductive.smooth
  infer_instance
private local instance : TopologicalSpace R := rationalPointTopology k J.X
private local instance : MeasurableSpace R := borel _
private local instance : BorelSpace R := ⟨rfl⟩
private local instance : IsTopologicalGroup R := rationalPoint_isTopologicalGroup k J.toGrp
private local instance : TopologicalSpace B := d.G.affinePointsTopologicalSpace _
private local instance : IsTopologicalGroup B := d.G.affinePointsIsTopologicalGroup _
private local instance : T2Space B := d.G.affinePointsT2Space _
private local instance : MeasurableSpace F := borel _
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : MulAction Γ X := galoisOnSections d.L d.lie.X
private local instance : MulAction B X := actionOnSections d.L d.lie.adjointAction
private local instance : SMulDistribClass Γ B X := galoisOnSections_distrib d.L d.lie.adjointAction
private local instance : Finite (RationalClasses B x) := d.finite
private local instance : (lieGroupHaar d.model d.L d.inducing).IsMulRightInvariant :=
  lieGroupHaar_right d.model d.L d.inducing d.reductive

variable (dt du : pointMeasure J) [dt.IsHaarMeasure] [du.IsHaarMeasure] {b : ℝ≥0}

/-- The same factor relates the quotient measures in each rational class. -/
theorem class_measure_smul (h : du = b • dt) (c : RationalClasses B x) :
    letI := (d.family dt).measurableSpace c
    b • (d.family du).measure c = (d.family dt).measure c := by
  let : TopologicalSpace (rationalPoints d.G) := rationalPointTopology k d.G.X
  let := rationalPoint_locallyCompactSpace k d.G
  let : LocallyCompactSpace F := (GaloisPoint.rationalFixedHomeomorph k d.L d.G
    d.inducing).symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  let := (d.family dt).measurableSpace c
  obtain ⟨hc, hb, e, he, ht⟩ := d.normalized dt c
  obtain ⟨_, _, f, hf, hu⟩ := d.normalized du c
  have eq : f = e := by
    ext a : 1
    exact Subtype.ext (Subtype.ext ((hf a).trans (he a).symm))
  subst f
  let := isMulRightInvariant_map e dt
  let := isMulRightInvariant_map e du
  let := e.isHaarMeasure_map dt
  have heq : du.map e = b • dt.map e := by
    rw [h]
    exact Measure.map_smul b (f := ⇑e) e.continuous.measurable.aemeasurable
  have hh := IsCompatible.smul_eq_smul (μH₂ := du.map e) hc ht hu (a := 1)
    (one_smul _ _).symm heq
  rw [one_smul] at hh
  exact hh

/-- Scaling the centralizer measure scales the stable Lie integral inversely. -/
theorem orbital_smul (h : du = b • dt) : b • d.orbital du = d.orbital dt := by
  let f := unitTest (lieUnitSet d.model d.integralLie d.lie d.L)
  change b • stableOrbitalIntegral B x (d.family du) f = stableOrbitalIntegral B x (d.family dt) f
  unfold stableOrbitalIntegral
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold classIntegral orbitalIntegral
  rw [← integral_smul_nnreal_measure, d.class_measure_smul dt du h c]
  rfl

end ReductiveLieOrbit
end Langlands.Ngo.Nonstandard
