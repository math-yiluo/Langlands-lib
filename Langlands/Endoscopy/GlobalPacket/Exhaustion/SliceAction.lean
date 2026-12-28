import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceOperators
import Langlands.Endoscopy.GlobalPacket.Exhaustion.PacketAction

/-! # Realization of restricted tuples of local actions on the Hecke module -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.Stabilization.Global.HeckeData Langlands.TraceFormula Langlands.Archimedean

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe r w

namespace AdmissibleFactors
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    {S₀ : Finset (FinitePlace F)} {I : Place F → Type r} {U : ∀ i, Set (I i)}
    (P : AdmissibleFactors.{r,w} X S₀ U) (a : ∀ i, I i)

/-- Continuity and local uniformity of the stabilizers of the chosen vectors
for the pullback of a tuple of local actions to the adelic group. -/
structure Pullback : Prop where
  continuous : ∀ i, IsContinuousRepresentation
    ((P.R i (a i)).ρ.comp (atPlace F X.G i).toMonoidHom)
  fixed : ∀ g : AdelicGroupPoints F X.G, ∃ S : Finset (Place F),
    ∀ᶠ h in 𝓝 g, ∀ i ∉ S, (P.R i (a i)).ρ (atPlace F X.G i h) (P.R i (a i)).unit =
      (P.R i (a i)).unit
  outside : ∃ S : Finset (Place F), ∀ i ∉ S, ∀ k ∈ sliceUnits X i,
    (P.R i (a i)).ρ k (P.R i (a i)).unit = (P.R i (a i)).unit

/-- Use the original local Hilbert spaces and the adelic coordinate actions. -/
def factors (h : P.Pullback a) : UnitaryFactors.{w} (AdelicGroupPoints F X.G) (Place F) where
  H i := (P.R i (a i)).H
  π i := (P.R i (a i)).ρ.comp (atPlace F X.G i).toMonoidHom
  continuous := h.continuous
  isometric i g := (P.R i (a i)).norm (atPlace F X.G i g)
  unit i := (P.R i (a i)).unit
  normalized i := (P.R i (a i)).norm_unit
  fixed := h.fixed

variable [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] {σ : Symmetries F X.G}

/-- The test action comes from the prescribed local factors and has a continuous
operator family of common finite-dimensional image on each parameter space. -/
def Realizes (A : SliceFamily X σ S₀)
    (τ : TestAction.{w} (HeckeDiscrete.volume X) (X.D.symmetric σ)) : Prop :=
  ∃ (h : P.Pullback a) (R : (P.factors a h).Product) (B : PacketAction X σ R),
    τ = B.toTestAction ∧ ∀ j, ∃ D : A.V j →L[ℂ] (R.V →L[ℂ] R.V),
      (∀ b, D b = B.act (A.test j b)) ∧ ∃ K : Submodule ℂ R.V,
        FiniteDimensional ℂ K ∧ ∀ b y, D b y ∈ K

end AdmissibleFactors

/-- Realize each restricted occurrence by a single integrated trace class
representation on the whole symmetric module, simultaneously at all levels. -/
def SliceActionStatement : Prop :=
  RestrictedHilbertStatement.{w} → PacketActionStatement.{w,0,0} →
  PureFactorsStatement.{w} → UniformRangeStatement.{w,0} → SliceFactorsStatement →
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (_ : HeckeDiscrete X),
    HeckeData.Covers X.U.K →
  ∀ {S₀ : Finset (FinitePlace F)} {I : Place F → Type r} {U : ∀ i, Set (I i)}
    (P : AdmissibleFactors.{r,w} X S₀ U)
    (N : AdelicHaarFactors F X.G (sliceUnits X) (slicePlaces S₀))
    {σ : Symmetries F X.G} (A : SliceFamily X σ S₀),
    (∀ j, ∃ M trace, P.OnSlice N A j M trace) →
    ∀ a : ∀ i, I i, {i | a i ∉ U i}.Finite → ∃ τ, P.Realizes a A τ

end Langlands.Endoscopy.GlobalPacket.Exhaustion
