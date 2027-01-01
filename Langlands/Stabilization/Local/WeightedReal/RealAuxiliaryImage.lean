import Langlands.Stabilization.Local.WeightedReal.RealOrbitalSum
import Langlands.Stabilization.Local.WeightedReal.AuxiliaryCharacterProjection

/-! # The stable part of the auxiliary image in a real chart -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean ArchIntegrals
open scoped CategoryTheory.MonObj Topology SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable (h : Transfer.Archimedean.OrbitalStatement.{0}) (Y : SmoothTarget ℝ)

local notation "D" => auxiliarySource Y.S
local notation "A" => realArchOrbital Y.J.V (D) h
local notation "k" => stable_converges Y.S Y.J.V h
local notation "B" => upstairs Y.S Y.J.V (k)

/-- Fibres of the projection over rational twisted conjugacy classes. -/
def realAuxiliaryOrbits (Y : SmoothTarget ℝ) (x : rationalPoints Y.H) :
    Set (rationalPoints Y.J.G) :=
  {y | (rationalTwist Y.θ).IsConjugate ⊤ x (Y.E.project y)}

/-- The natural projection is evaluation of the auxiliary test by its
germs along any finite union of supporting orbits. -/
def RealAuxiliaryProjects (δ : (A).Q →L[ℂ] ℂ) (ρ : (B).Q →L[ℂ] ℂ) : Prop :=
  ∀ R : Set (rationalPoints Y.J.G), R.Finite →
    δ ∈ (A).supported (⋃ x ∈ R, realOrbit Y.J.α x) →
    ∀ (g : (B).tests.Test) (u : (A).tests.Test),
      (∀ x ∈ ⋃ y ∈ R, realOrbit Y.J.α y, u.val =ᶠ[𝓝 x] g.val) →
        ρ ((B).proj g) = δ ((A).proj u)

/-- The auxiliary image of the geometric part of a subspace of the
ordinary invariant dual. The span allows a definition before proving
that a single representative suffices. -/
def realAuxiliaryImage (M : Submodule ℂ ((A).Q →L[ℂ] ℂ)) :
    Submodule ℂ ((B).Q →L[ℂ] ℂ) :=
  Submodule.span ℂ {ρ | ∃ δ ∈ M ⊓ realGeom Y.J.V (D) h, RealAuxiliaryProjects h Y δ ρ}

/-- Stable geometric forms, viewed in the auxiliary invariant dual by
precomposition with passage to the stable quotient. -/
def realAuxiliaryStable (T : ∀ p : Regular Y.J.α, StableRepresentatives Y.J.α p) :
    Submodule ℂ ((B).Q →L[ℂ] ℂ) :=
  let i : (SI Y.S Y.J.V (k) T →L[ℂ] ℂ) →ₗ[ℂ] ((B).Q →L[ℂ] ℂ) :=
    { toFun := fun ε => ε.comp (stabilize Y.S Y.J.V (k) T)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  ((stableSpace Y.S Y.J.V (k) T).geometric (realAuxiliaryOrbits Y)).map i

set_option maxHeartbeats 3200000 in
/-- The auxiliary stable image identity of MW V.2.1 (6) under the fibre
conditions, with its application to the matching equations. -/
def RealAuxiliaryImageStatement : Prop :=
  Transfer.Archimedean.CentralAverageStatement.{0} →
  ∀ (h : Transfer.Archimedean.OrbitalStatement.{0}) (Y : SmoothTarget ℝ)
    (dc : Measure (rationalPoints Y.E.C.toGrp)) [dc.IsHaarMeasure],
    let E := auxiliarySource Y.S
    let U := realArchOrbital Y.J.V E h
    let l := stable_converges Y.S Y.J.V h
    let V := upstairs Y.S Y.J.V l
    let G := realGeom Y.J.V E h
    let I := realAuxiliaryImage h Y
    (∀ M ρ, ρ ∈ I M ↔ ρ ∈ V.geometric (realAuxiliaryOrbits Y) ∧
      ∃ δ ∈ M ⊓ G, RealAuxiliaryProjects h Y δ ρ) ∧
    (Y.S.Coherent →
    ∀ (J : GroupScheme (Spec (CommRingCat.of ℝ))) (j : J ⟶ Y.J.G), IsDerivedSubgroup j →
    ∀ (T : ∀ p : Regular Y.J.α, StableRepresentatives Y.J.α p)
      (M : Submodule ℂ (U.Q →L[ℂ] ℂ)), RealFibreConditions h Y.J E j M →
    let S := stableSpace Y.S Y.J.V l T
    let q := stabilize Y.S Y.J.V l T
    I (M ⊓ regularStableDual Y.J.V E h) = I M ⊓ realAuxiliaryStable h Y T ∧
    ∀ (X : SmoothGroup ℝ) (N : NormData X.α Y.θ) (W : SourceData X.α)
      (b : N.Pairs Y.E → ℂˣ) (ξ : (realArchOrbital X.V W h).Q →L[ℂ] ℂ),
      ξ ∈ realMatchingImage h X Y N W b M ↔ ξ ∈ realGeom X.V W h ∧
        ∃ ε ∈ S.geometric (realAuxiliaryOrbits Y), ε.comp q ∈ I M ∧
          ∀ (f : X.tests) (g : S.tests.Test), Matches N W Y.S b f (toAux Y.S Y.J.V g) →
            ξ ((realArchOrbital X.V W h).proj f) = ε (S.proj g))

#check realAuxiliaryOrbits
#check RealAuxiliaryProjects
#check realAuxiliaryImage
#check realAuxiliaryStable
#check RealAuxiliaryImageStatement

end Langlands.Stabilization.Local.WeightedReal
