import Langlands.Endoscopy.GeometricTransfer.KTranspose

/-! # The real auxiliary targets and the diagram on K-space quotients -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

/-- One system of auxiliary choices for a real stable test quotient.
The reference measure downstairs is separate from the measures upstairs in `S`. -/
structure RealStable where
  H : GroupScheme (Spec (CommRingCat.of ℝ))
  J : GroupScheme (Spec (CommRingCat.of ℝ))
  [affineHom : IsAffineHom H.X.hom]
  [affine : IsAffine H.X.left]
  [upAffine : IsAffine J.X.left]
  [finiteType : LocallyOfFiniteType H.X.hom]
  [upFiniteType : LocallyOfFiniteType J.X.hom]
  θ : H ≅ H
  φ : J ≅ J
  E : Auxiliary θ φ
  S : StableData E
  W : Type
  [norm : NormedAddCommGroup W]
  [normedSpace : NormedSpace ℝ W]
  [charts : ChartedSpace W (rationalPoints J)]
  [lie : LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  k : ArchIntegrals.StableConverges S W
  T : ∀ p : Regular φ, StableRepresentatives φ p
  dh : Measure (rationalPoints H)
  [haar : dh.IsHaarMeasure]

namespace RealStable
attribute [scoped instance] affineHom affine upAffine finiteType upFiniteType norm normedSpace
  charts lie haar
variable (Y : RealStable)

abbrev orbital : ArchOrbital.{0,0,0} := ArchIntegrals.stableSpace Y.S Y.W Y.k Y.T
abbrev SI := Y.orbital.Q
abbrev points := rationalPoints Y.H
abbrev measuredTests := Y.SI ⊗[ℂ] HaarLine.Mes Y.points

/-- Semisimple support is pulled back from the group below the central extension. -/
def locus (U : Set Y.points) : Set Y.orbital.X := Y.E.project ⁻¹' overSemisimple Y.θ U

abbrev stableOver (U : Set Y.points) := ArchIntegrals.stableOver Y.S Y.W Y.k Y.T U
abbrev measuredOver (U : Set Y.points) := ↥(Y.stableOver U) ⊗[ℂ] HaarLine.DualMes Y.points

theorem stableOver_eq (U : Set Y.points) : Y.stableOver U = Y.orbital.supported (Y.locus U) := rfl

@[simp] theorem stableOver_empty : Y.stableOver ∅ = ⊥ :=
  ArchIntegrals.stableOver_empty Y.S Y.W Y.k Y.T

abbrev measuredCoord : Y.measuredTests ≃ₗ[ℂ] Y.SI := HaarLine.testCoord Y.dh Y.SI
abbrev distCoord (U : Set Y.points) : Y.measuredOver U ≃ₗ[ℂ] Y.stableOver U :=
  HaarLine.distCoord Y.dh ↥(Y.stableOver U)

end RealStable

variable {K : MW.KSpace} (C : KOrbital.Data K)

/-- A system of Levi indices and continuous maps on real orbital quotients.
Occurrences of the same pair use a single stable quotient. -/
structure KDiagram where
  Proper : Type
  levi : Proper → MW.KSpace
  components : ∀ p, KOrbital.Data (levi p)
  constant : ∀ p, KOrbital.I C →L[ℂ] KOrbital.I (components p)
  E : Type
  Plus : Type
  [finiteE : Finite E]
  [finitePlus : Finite Plus]
  top : E ↪ Plus
  stable : Plus → RealStable
  aut : ∀ i, Subgroup ((stable i).SI ≃ₗ[ℂ] (stable i).SI)
  [finiteAut : ∀ i, Finite (aut i)]
  cont : ∀ i (g : aut i), Continuous g.val
  Relevant : E → Type
  pair : ∀ e, Relevant e → Plus
  restrict : ∀ e r, (stable (top e)).SI →L[ℂ] (stable (pair e r)).SI
  Irrelevant : E → Type
  auxiliary : ∀ e, Irrelevant e → RealStable
  auxRestrict : ∀ e r, (stable (top e)).SI →L[ℂ] (auxiliary e r).SI

namespace KDiagram
variable {C} (Z : KDiagram C)

abbrev upper (e : Z.E) := Z.stable (Z.top e)

/-- Underlying algebraic diagram in Haar coordinates. -/
abbrev diagram : Diagram.{0,0,0} where
  source := (KOrbital.invariant C).tests
  Proper := Z.Proper
  levi p := (KOrbital.invariant (Z.components p)).tests
  constant p := (Z.constant p).toLinearMap
  E := Z.E
  Plus := Z.Plus
  finiteE := Z.finiteE
  finitePlus := Z.finitePlus
  top := Z.top
  stable i := (Z.stable i).orbital.tests
  aut := Z.aut
  Relevant := Z.Relevant
  pair := Z.pair
  restrict e r := (Z.restrict e r).toLinearMap
  Irrelevant := Z.Irrelevant
  auxiliary e r := (Z.auxiliary e r).orbital.tests
  auxRestrict e r := (Z.auxRestrict e r).toLinearMap

/-- Continuous simultaneous map for a family of continuous test transfers. -/
def tests (L : ∀ e, KOrbital.I C →L[ℂ] (Z.upper e).SI) :
    KOrbital.I C →L[ℂ] (∀ e, (Z.upper e).SI) := ContinuousLinearMap.pi L

open scoped RealStable

/-- The same map with all measure factors. -/
def measuredTests (L : ∀ e, KOrbital.I C →L[ℂ] (Z.upper e).SI) :
    KOrbital.I C ⊗[ℂ] KOrbital.Mes C →ₗ[ℂ] (∀ e, (Z.upper e).measuredTests) :=
  LinearMap.pi fun e => KOrbital.measuredTests C (L e) (Z.upper e).dh

variable (L : ∀ e, KOrbital.I C →L[ℂ] (Z.upper e).SI)

theorem measuredTests_apply (x : KOrbital.I C ⊗[ℂ] KOrbital.Mes C) (e : Z.E) :
    (Z.upper e).measuredCoord (Z.measuredTests L x e) =
      Z.tests L (KOrbital.testCoord C (KOrbital.I C) x) e :=
  KOrbital.measuredTests_coord C (L e) (Z.upper e).dh x

theorem mem_cuspidal (x : KOrbital.I C) :
    x ∈ Z.diagram.cuspidal ↔ ∀ p, Z.constant p x = 0 := Submodule.mem_iInf _

theorem mem_stableCuspidal (e : Z.E) (y : (Z.upper e).SI) :
    y ∈ Z.diagram.stableCuspidal e ↔
      (∀ r, Z.restrict e r y = 0) ∧ (∀ r, Z.auxRestrict e r y = 0) :=
  and_congr (Submodule.mem_iInf _) (Submodule.mem_iInf _)

end KDiagram
end Langlands.Endoscopy.GeometricTransfer
