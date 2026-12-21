import Langlands.Ngo.Nonstandard.LiePicard
import Langlands.Endoscopy.LocalDuality.KappaTransporter

/-! # The unit κ-orbital integral on a Lie algebra -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MulAction
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.GaloisCocycle
open Langlands.GroupScheme.ActionStabilizer Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo

open Nonstandard Nonstandard.ReductiveLieOrbit
open Endoscopy.ActionOrbital Endoscopy.StableOrbit Endoscopy.TwistedConjugacy
open Endoscopy.LocalDuality

universe u

attribute [local instance] fieldL algebraL galoisL closedL topL ringL t2L RelativeVector.affine

section
variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {J : CommGroupScheme (Spec (.of k))}
  [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom] (d : ReductiveLieOrbit J)

local notation "B" => d.G.affinePoints (CommAlgCat.of k d.L)
local notation "Γ" => (d.L ≃ₐ[k] d.L)
local notation "x" => fixedSection d.L d.point
local notation "X" => (cover k d.L ⟶ d.lie.X)

local instance : IsAffine d.G.X.left := by
  have := d.reductive.isAffineHom
  exact isAffine_of_isAffineHom d.G.X.hom
local instance : LocallyOfFiniteType d.G.X.hom := by
  have := d.reductive.smooth
  infer_instance
local instance : MulAction Γ X := galoisOnSections d.L d.lie.X
local instance : MulAction B X := actionOnSections d.L d.lie.adjointAction
local instance : SMulDistribClass Γ B X := galoisOnSections_distrib d.L d.lie.adjointAction
local instance : Finite (RationalClasses B x) := d.finite

/-- Evaluate the specified character after carrying the transporter class
back along the given centralizer isomorphism. -/
def lieOrbitWeight (χ : TorusH1 k d.L J →* ℂˣ) :
    LocallyConstantH1 Γ (isotropy B x) → ℂ :=
  let e := coefficientStabilizerEquiv d.L d.lie.adjointAction d.point d.centralizer
  orbitWeight e.symm (by
    intro σ a
    apply e.injective
    rw [e.apply_symm_apply]
    apply Subtype.ext
    rw [coefficientStabilizerEquiv_conjugate]
    exact (congrArg (fun b : isotropy B x => σ • b.val) (e.apply_symm_apply a)).symm) χ

local instance : TopologicalSpace B := d.G.affinePointsTopologicalSpace _
local instance : IsTopologicalGroup B := d.G.affinePointsIsTopologicalGroup _
local instance : MeasurableSpace (fixedGroup Γ B) := borel _
local instance : BorelSpace (fixedGroup Γ B) := ⟨rfl⟩
local instance : TopologicalSpace (rationalPoints J.toGrp) := rationalPointTopology k J.X
local instance : MeasurableSpace (rationalPoints J.toGrp) := borel _
local instance : BorelSpace (rationalPoints J.toGrp) := ⟨rfl⟩
local instance : IsTopologicalGroup (rationalPoints J.toGrp) := rationalPoint_isTopologicalGroup k J.toGrp

variable (dt : pointMeasure J) [dt.IsHaarMeasure]

/-- The Lie lattice test, using the mass-one measure on the integral group
and the quotient measures attached to the given centralizer measure. -/
def kappaLieIntegral (χ : TorusH1 k d.L J →* ℂˣ) : ℂ :=
  kappaOrbitalIntegral B x (GaloisPoint.conjugate_isLocallyConstant k d.L d.G)
    (d.family dt) (lieOrbitWeight d χ) (unitTest (lieUnitSet d.model d.integralLie d.lie d.L))

/-- Normalized quotient measures give the same weighted integral. -/
def KappaLieComparison : Prop :=
  kappaLieIntegral d dt 1 = d.orbital dt ∧
  ∀ A : OrbitalFamily B x,
    IsNormalized B x (sectionIsotropy d.L d.lie.adjointAction d.point d.centralizer)
      (lieGroupHaar d.model d.L d.inducing) dt A →
    ∀ χ, kappaLieIntegral d dt χ =
      kappaOrbitalIntegral B x (GaloisPoint.conjugate_isLocallyConstant k d.L d.G)
        A (lieOrbitWeight d χ) (unitTest (lieUnitSet d.model d.integralLie d.lie d.L))

end

/-- The specialization at the trivial character and independence of the
normalized family for the unit κ-orbital integral. -/
def KappaLieIntegralStatement : Prop :=
  ∀ {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {J : CommGroupScheme (Spec (.of k))}
    [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom] (d : ReductiveLieOrbit J),
    letI := rationalPointTopology k J.X
    letI : MeasurableSpace (rationalPoints J.toGrp) := borel _
    ∀ (dt : pointMeasure J) [dt.IsHaarMeasure], KappaLieComparison d dt

end Langlands.Ngo
