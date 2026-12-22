import Langlands.Endoscopy.MW.KSpace
import Langlands.Endoscopy.GeometricTransfer.ArchProduct
import Langlands.Endoscopy.GeometricTransfer.ArchQuotients

/-! # Invariant orbital integrals on a real K-space -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.KOrbital
open Langlands.Analysis Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G}

/-- Analytic data of a real component in its rational chart. -/
structure Component (α : G ≅ G) where
  [affine : IsAffine G.X.left]
  [affineHom : IsAffineHom G.X.hom]
  [finiteType : LocallyOfFiniteType G.X.hom]
  D : SourceData α
  M : ArchIntegrals.Neutral D
  V : Type
  [norm : NormedAddCommGroup V]
  [normedSpace : NormedSpace ℝ V]
  [charts : ChartedSpace V (rationalPoints G)]
  [lie : LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  h : ArchIntegrals.SourceConverges D V

/-- The component orbital integral uses the neutral centralizer measure. -/
def Component.orbital (c : Component α) : ArchOrbital.{0,0,0} := by
  letI := c.affine
  letI := c.affineHom
  letI := c.finiteType
  letI := c.norm
  letI := c.normedSpace
  letI := c.charts
  letI := c.lie
  exact ArchIntegrals.invariant c.D c.M c.V c.h

/-- One choice of analytic data in each component of the given K-space. -/
abbrev Data (K : MW.KSpace) := ∀ i, Component (K.θ i)

variable {K : MW.KSpace} (C : Data K)

/-- Tests on the disjoint union, expressed in a common measure coordinate. -/
def invariant : ArchOrbital.{0,0,0} :=
  ArchOrbital.family (fun i => (C i).orbital) measureFrame

abbrev I := (invariant C).Q

/-- Components split the invariant quotient topologically. -/
def equiv : I C ≃L[ℂ] (∀ i, (C i).orbital.Q) :=
  ArchOrbital.Family.equiv (fun i => (C i).orbital) measureFrame

theorem equiv_proj (f : ∀ i, (C i).orbital.tests.Test) (i : K.family.Index) :
    equiv C ((invariant C).proj f) i = (C i).orbital.proj (f i) := rfl

theorem eval (x : I C) (i : K.family.Index) (p : Regular (K.θ i)) :
    (invariant C).tests.eval ⟨i, p⟩ x = (C i).orbital.tests.eval p (equiv C x i) :=
  ArchOrbital.Family.eval (fun i => (C i).orbital) measureFrame x i p

theorem value (f : ∀ i, (C i).orbital.tests.Test) (x : K.points) :
    (invariant C).value f x = (C x.1).orbital.value (f x.1) x.2 := rfl

/-- Full-centralizer formula for a regular orbital integral on the K-space. -/
theorem eval_proj (f : ∀ i, (C i).orbital.tests.Test) (i : K.family.Index)
    (p : Regular (K.θ i)) :
    letI := (C i).affine
    letI := (C i).affineHom
    letI := (C i).finiteType
    letI := (C i).norm
    letI := (C i).normedSpace
    letI := (C i).charts
    (invariant C).tests.eval ⟨i, p⟩ ((invariant C).proj f) =
      (targetRoot p : ℂ) * ArchIntegrals.index (C i).D (C i).M p *
        sourceOrbital (V := (C i).V) (C i).D p (f i) := by
  rfl

/-- The regular indices of the orbital quotient are exactly the strongly regular K-points. -/
def regularEquiv : (invariant C).tests.Index ≃ {x : K.points // K.StronglyRegular x} where
  toFun p := ⟨⟨p.1, p.2.val⟩, p.2.property⟩
  invFun x := ⟨x.val.1, ⟨x.val.2, x.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Langlands.Endoscopy.GeometricTransfer.KOrbital
