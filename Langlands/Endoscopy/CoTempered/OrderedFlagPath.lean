import Langlands.Endoscopy.CoTempered.FlagPath
import Langlands.Endoscopy.CoTempered.OrderedFlagMass

/-! # The two paths of flag integrals from relative-root orders -/


noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining

universe u
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

universe v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {b : ℕ+} {k N : ℕ}

namespace FlagSeries

variable (X Y : FlagSeries.{u,v} G b k)

variable (C : FlagCompact G)

attribute [local instance] affine finiteType monoSplit monoFactor

variable {X Y C}

namespace Move
variable (f : X.Move Y C)

variable (hG : IsConnectedReductive G) (labels : Fin N → Coordinate b k)
  (s t : Fin N → ℤ) (ρ : MatrixRepresentation G (Fin N))

/-- The geometric and scalar data needed at one specified pair of orders.
The common Levi, chambers, Haar measures and standard integral are derived. -/
structure OrderedData where
  r' : ParabolicRootPresentation (Y.p ≫ (G.innerIso f.g).inv) (f.i.hom ≫ Y.l) X.a
  blocks : letI : Fintype (relativeWeylGroup X.r.data.i) :=
      @Fintype.ofFinite _ (hG.finite_relativeWeylGroup X.r.data.i X.r.isCompatible.maximalSplit)
    OrderedDiagonalBlocks X.r r' labels X.δ s t ρ
  mass : ℝ≥0
  nonzero : mass ≠ 0
  num : unramifiedRegularFunctions (X.series C).ν
  den : unramifiedRegularFunctions (X.series C).ν
  regular : ∃ x, den.val ((X.series C).χ x) ≠ 0

variable {f hG labels s t ρ} [Mono ρ.hom.hom] (d : f.OrderedData hG labels s t ρ)
  (e : Fin k → ℝ) (step : DiagramStep labels e s t)
  (ha : X.π.IsAdmissible) (hl : X.π.HasFiniteLength)

/-- The actual continued integral at one arrow of the two paths. -/
def OrderedData.integral : (X.series C).IntegralData (Y.series C) := by
  letI : Fintype (relativeWeylGroup X.r.data.i) :=
    @Fintype.ofFinite _ (hG.finite_relativeWeylGroup X.r.data.i X.r.isCompatible.maximalSplit)
  exact FlagCompact.Ordered.fromMass X.r Y.r C f.g f.i f.hi X.δ Y.δ f.hδ X.π Y.π f.E
    hG ha hl d.blocks e step d.mass d.nonzero d.num d.den d.regular

theorem OrderedData.integral_change : (d.integral e step ha hl).change = f.change := rfl

theorem OrderedData.integral_apply (x : Parameters b k) (v : X.π) :
    (d.integral e step ha hl).change.identify x v = f.E v := rfl

theorem OrderedData.integral_scalar (z : (d.integral e step ha hl).Ω) :
    (d.integral e step ha hl).scalar z = d.num.val z.val / d.den.val z.val := rfl

theorem OrderedData.integral_chamber :
    RayChamber labels s t (X.series C) (d.integral e step ha hl).Ω d.den := by
  let : Fintype (relativeWeylGroup X.r.data.i) :=
    @Fintype.ofFinite _ (hG.finite_relativeWeylGroup X.r.data.i X.r.isCompatible.maximalSplit)
  exact FlagCompact.Ordered.fromMass_chamber X.r Y.r C f.g f.i f.hi X.δ Y.δ f.hδ X.π Y.π f.E
    hG ha hl d.blocks e step d.mass d.nonzero d.num d.den d.regular

end Move

variable (hG : IsConnectedReductive G) (labels : Fin N → Coordinate b k)
  (e : Fin k → ℝ)

/-- Data in the matrix coordinates of the source flag. The indexing of
the coordinates is fixed, but the basis can change between arrows. -/
structure OrderedEdge (f : X.Move Y C) (s t : Fin N → ℤ) where
  ρ : MatrixRepresentation G (Fin N)
  faithful : Mono ρ.hom.hom
  data : f.OrderedData hG labels s t ρ

namespace OrderedEdge
variable {hG labels} {f : X.Move Y C} {s t : Fin N → ℤ}
  (d : OrderedEdge hG labels f s t) (step : DiagramStep labels e s t)
  (ha : X.π.IsAdmissible) (hl : X.π.HasFiniteLength)

def integral : (X.series C).IntegralData (Y.series C) := by
  letI := d.faithful
  exact d.data.integral e step ha hl

theorem representative : (d.integral e step ha hl).change.w.rep = f.g := rfl

theorem identify (x : Parameters b k) (v : X.π) :
    (d.integral e step ha hl).change.identify x v = f.E v := rfl


theorem chamber : RayChamber labels s t (X.series C) (d.integral e step ha hl).Ω d.data.den := by
  let := d.faithful
  exact d.data.integral_chamber e step ha hl
end OrderedEdge

open BlockOrders

/-- Flag geometry of the diagram. The translated top node, its coefficient map,
all six pairs of block orders and all convergence steps are fixed internally. -/
structure OrderedPaths (C : FlagCompact G) where
  P₂ : FlagSeries.{u,v} G b k
  P₁ : FlagSeries.{u,v} G b k
  P₀ : FlagSeries.{u,v} G b k
  wP₁ : FlagSeries.{u,v} G b k
  wP₀ : FlagSeries.{u,v} G b k
  w : P₂.Reflection
  left : P₂.Move P₁ C
  lower : P₁.Move P₀ C
  reflect : P₀.Move wP₀ C
  right : (w.target C).Move wP₁ C
  lower' : wP₁.Move wP₀ C
  reorder : OrderedEdge hG labels left (sorted (exponent labels e) (wings labels))
    (middle (exponent labels e) (wings labels))
  long : OrderedEdge hG labels lower (middle (exponent labels e) (wings labels))
    (bottom (exponent labels e) (wings labels))
  base : OrderedEdge hG labels reflect (bottom (exponent labels e) (wings labels))
    (bottom (exponent labels e) (-wings labels))
  top : OrderedEdge hG labels (w.move C) (sorted (exponent labels e) (wings labels))
    (sorted (exponent labels e) (-wings labels))
  reorder' : OrderedEdge hG labels right (sorted (exponent labels e) (-wings labels))
    (middle (exponent labels e) (-wings labels))
  long' : OrderedEdge hG labels lower' (middle (exponent labels e) (-wings labels))
    (bottom (exponent labels e) (-wings labels))
  admissible : P₂.π.IsAdmissible
  length : P₂.π.HasFiniteLength

namespace OrderedPaths
variable {hG labels e} (D : OrderedPaths.{u,v} hG labels e C)

/-- Assemble the two paths from the six standard integrals at the indicated
masses and regular ratios. Only the sorted source carries length hypotheses. -/
def diagram : IntegralDiagram.{u,v} b k C.K := by
  have h₁ := D.left.admissible D.admissible
  have l₁ := D.left.finiteLength D.length
  have h₂' := (D.w.move C).admissible D.admissible
  have l₂' := (D.w.move C).finiteLength D.length
  exact IntegralDiagram.ofChart (P₂ := D.P₂.series C)
    (w₂ := D.P₂.lift D.P₂ C D.w.g D.w.i D.w.hi) (T := D.w.chart C)
    (P₁ := D.P₁.series C) (P₀ := D.P₀.series C)
    (wP₁ := D.wP₁.series C) (wP₀ := D.wP₀.series C) (D.w.chart_eq C)
    (D.reorder.integral e (.inl .left) D.admissible D.length)
    (D.long.integral e (.inl .long) h₁ l₁)
    (D.base.integral e (.inr ⟨rfl, rfl⟩) (D.lower.admissible h₁) (D.lower.finiteLength l₁))
    (D.top.integral e (.inl .top) D.admissible D.length) rfl (fun _ _ => rfl)
    (D.reorder'.integral e (.inl .right) h₂' l₂')
    (D.long'.integral e (.inl .translated) (D.right.admissible h₂') (D.right.finiteLength l₂'))
    D.admissible

theorem top_rep : D.diagram.sorted.change.w.rep = D.w.g := by
  rw [D.diagram.top]
  rfl

theorem right_rep : D.diagram.reorder'.change.w.rep = D.right.g := by
  have h := Series.IntegralData.sourceChart_lift (D.w.chart_eq C)
    (D.reorder'.integral e (.inl .right) ((D.w.move C).admissible D.admissible)
      ((D.w.move C).finiteLength D.length))
  exact congrArg (fun w => w.rep) h

theorem bottom_rep : D.diagram.bottom.change.w.rep = D.reflect.g := rfl

theorem bottom_scalar (z : D.diagram.bottom.Ω) :
    D.diagram.bottom.scalar z = D.base.data.num.val z.val / D.base.data.den.val z.val := rfl

end OrderedPaths
end FlagSeries
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
