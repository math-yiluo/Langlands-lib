import Langlands.Endoscopy.CoTempered.FlagMass
import Langlands.Endoscopy.CoTempered.FlagTranslate
import Langlands.GroupScheme.Rational.ReductiveWeylFaithfulness
import Langlands.Representation.Aubert.General.OperatorTransport

/-! # Flag and lift data for the two paths of the diagram -/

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

/-- One rational flag with the indexed rational characters and the
untwisted smooth representation of its literal Levi point subgroup. -/
structure FlagSeries (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (b : ℕ+) (k : ℕ) where
  A : CommGroupScheme (Spec (CommRingCat.of F))
  M : GroupScheme (Spec (CommRingCat.of F))
  P : GroupScheme (Spec (CommRingCat.of F))
  p : P ⟶ G
  l : M ⟶ P
  a : A.toGrp ⟶ M
  r : ParabolicRootPresentation p l a
  δ : Index b k → rationalCharacters M
  π : SmoothRep.{0,u,v} ℂ (parabolicLeviPointSubgroup p l)

namespace FlagSeries

variable (X Y : FlagSeries.{u,v} G b k)

local instance affine : IsAffine X.M.X.left := by
  have := X.r.isCompatible.levi.isConnectedReductive.isAffineHom
  exact isAffine_of_isAffineHom X.M.X.hom

local instance finiteType : LocallyOfFiniteType X.M.X.hom := by
  have := X.r.isCompatible.levi.isConnectedReductive.smooth
  infer_instance

local instance monoSplit : Mono X.r.data.i.hom.hom.left :=
  X.r.isCompatible.maximalSplit.isSplitSubtorus.mono

local instance monoFactor : Mono (CommGroupScheme.groupHom X.r.data.f).hom.hom.left := by
  have : Mono ((CommGroupScheme.groupHom X.r.data.f).hom.hom.left ≫ X.r.data.i.hom.hom.left) := by
    change Mono (CommGroupScheme.groupHom X.r.data.f ≫ X.r.data.i).hom.hom.left
    rw [X.r.isCompatible.factor_comp]
    have := X.r.isCompatible.splitComponent.isCentralSplitTorus.1.mono
    have := X.r.isCompatible.levi.isClosedSubgroup.mono
    have := X.r.isCompatible.parabolic.isClosedSubgroup.mono
    change Mono (X.a.hom.hom.left ≫ X.l.hom.hom.left ≫ X.p.hom.hom.left)
    infer_instance
  exact mono_of_mono _ X.r.data.i.hom.hom.left

variable (C : FlagCompact G)

def series : Series.{u,v,0} (Parameters b k) C.K := FlagCompact.series X.r C X.δ X.π

/-- Conjugation of the Levi is the sole group input of the lift. -/
def lift (g : rationalPoints G) (i : X.M ≅ Y.M)
    (hi : i.hom ≫ Y.l ≫ Y.p = (X.l ≫ X.p) ≫ (G.innerIso g).hom) :
    Lift (X.series C).D (Y.series C).D :=
  Valuations.pointLift
    (FlagCompact.split X.r X.r.leviSubgroup_isGeometricUnipotentRadical_radicalHom)
    (FlagCompact.radical_closed X.r X.r.leviSubgroup_isGeometricUnipotentRadical_radicalHom)
    (FlagCompact.split Y.r Y.r.leviSubgroup_isGeometricUnipotentRadical_radicalHom)
    (FlagCompact.radical_closed Y.r Y.r.leviSubgroup_isGeometricUnipotentRadical_radicalHom) g i hi

structure Move where
  g : rationalPoints G
  i : X.M ≅ Y.M
  hi : i.hom ≫ Y.l ≫ Y.p = (X.l ≫ X.p) ≫ (G.innerIso g).hom
  hδ : ∀ j, characterRestrict i.hom (Y.δ j) = X.δ j
  E : ((X.lift Y C g i hi).act X.π.representation).Equiv Y.π.representation

/-- Data for the sorted reflection, before specifying character
coordinates or the coefficient map on its target. -/
structure Reflection where
  g : rationalPoints G
  i : X.M ≅ X.M
  hi : i.hom ≫ X.l ≫ X.p = (X.l ≫ X.p) ≫ (G.innerIso g).hom

namespace Reflection
variable {X} (w : X.Reflection)

def characters (j : Index b k) := characterRestrict w.i.inv (X.δ j)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [Smooth G.X.hom] in
theorem restrict (j : Index b k) : characterRestrict w.i.hom (w.characters j) = X.δ j := by
  unfold characters
  rw [← AddMonoidHom.comp_apply, ← characterRestrict_comp, Iso.hom_inv_id,
    characterRestrict_id, AddMonoidHom.id_apply]

def target : FlagSeries.{u,v} G b k :=
  { X with δ := w.characters, π := ((X.series C).translate (X.lift X C w.g w.i w.hi)).A }

def move : X.Move (w.target C) C where
  g := w.g
  i := w.i
  hi := w.hi
  hδ := w.restrict
  E := Representation.Equiv.refl _

def chart : ((X.series C).translate (X.lift X C w.g w.i w.hi)).NormChart :=
  FlagCompact.translatedChart X.r C w.g w.i w.hi X.δ w.characters X.π

theorem chart_eq : w.chart C = ((X.series C).translate (X.lift X C w.g w.i w.hi)).normChart :=
  FlagCompact.translatedChart_eq X.r C w.g w.i w.hi X.δ w.characters w.restrict X.π

end Reflection

variable {X Y C}

namespace Move
variable (f : X.Move Y C)

def change : (X.series C).WeylChange (Y.series C) :=
  FlagCompact.change X.r Y.r C f.g f.i f.hi X.δ Y.δ f.hδ X.π Y.π f.E

include f in
theorem finiteLength (h : X.π.HasFiniteLength) : Y.π.HasFiniteLength := by
  let e : SmoothRep.pullback f.change.w.levi.symm X.π ≅ Y.π := SmoothRep.mkIso f.E
  exact SmoothRep.hasFiniteLength_of_iso e
    (SmoothRep.pullbackFunctor_preservesFiniteLength f.change.w.levi.symm X.π h)

include f in
theorem admissible (h : X.π.IsAdmissible) : Y.π.IsAdmissible := f.change.admissible h

variable (hG : IsConnectedReductive G) (labels : Fin N → Coordinate b k)
  (s t : Fin N → ℤ) (ρ : MatrixRepresentation G (Fin N))

/-- The geometric and scalar data needed at one specified pair of orders.
The common Levi, chambers, Haar measures and standard integral are derived. -/
structure Data where
  r' : ParabolicRootPresentation (Y.p ≫ (G.innerIso f.g).inv) (f.i.hom ≫ Y.l) X.a
  blocks : letI : Fintype (relativeWeylGroup X.r.data.i) :=
      @Fintype.ofFinite _ (hG.finite_relativeWeylGroup X.r.data.i X.r.isCompatible.maximalSplit)
    DiagonalBlocks X.r r' labels X.δ s t ρ
  mass : ℝ≥0
  nonzero : mass ≠ 0
  num : unramifiedRegularFunctions (X.series C).ν
  den : unramifiedRegularFunctions (X.series C).ν
  regular : ∃ x, den.val ((X.series C).χ x) ≠ 0

variable {f hG labels s t ρ} [Mono ρ.hom.hom] (d : f.Data hG labels s t ρ)
  (e : Fin k → ℝ) (step : DiagramStep labels e s t)
  (ha : X.π.IsAdmissible) (hl : X.π.HasFiniteLength)

/-- The actual continued integral at one arrow of the two paths. -/
def Data.integral : (X.series C).IntegralData (Y.series C) := by
  letI : Fintype (relativeWeylGroup X.r.data.i) :=
    @Fintype.ofFinite _ (hG.finite_relativeWeylGroup X.r.data.i X.r.isCompatible.maximalSplit)
  exact FlagCompact.fromMass X.r Y.r C f.g f.i f.hi X.δ Y.δ f.hδ X.π Y.π f.E
    hG ha hl d.blocks e step d.mass d.nonzero d.num d.den d.regular

theorem Data.integral_change : (d.integral e step ha hl).change = f.change := rfl

theorem Data.integral_apply (x : Parameters b k) (v : X.π) :
    (d.integral e step ha hl).change.identify x v = f.E v := rfl

theorem Data.integral_scalar (z : (d.integral e step ha hl).Ω) :
    (d.integral e step ha hl).scalar z = d.num.val z.val / d.den.val z.val := rfl

end Move

variable (hG : IsConnectedReductive G) (labels : Fin N → Coordinate b k)
  (e : Fin k → ℝ)

/-- Data in the matrix coordinates of the source flag. The indexing of
the coordinates is fixed, but the basis can change between arrows. -/
structure Edge (f : X.Move Y C) (s t : Fin N → ℤ) where
  ρ : MatrixRepresentation G (Fin N)
  faithful : Mono ρ.hom.hom
  data : f.Data hG labels s t ρ

namespace Edge
variable {hG labels} {f : X.Move Y C} {s t : Fin N → ℤ}
  (d : Edge hG labels f s t) (step : DiagramStep labels e s t)
  (ha : X.π.IsAdmissible) (hl : X.π.HasFiniteLength)

def integral : (X.series C).IntegralData (Y.series C) := by
  letI := d.faithful
  exact d.data.integral e step ha hl

theorem representative : (d.integral e step ha hl).change.w.rep = f.g := rfl

theorem identify (x : Parameters b k) (v : X.π) :
    (d.integral e step ha hl).change.identify x v = f.E v := rfl

end Edge

open BlockOrders

/-- Flag geometry of the diagram. The translated top node, its coefficient map,
all six pairs of block orders and all convergence steps are fixed internally. -/
structure Paths (C : FlagCompact G) where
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
  reorder : Edge hG labels left (sorted (exponent labels e) (wings labels))
    (middle (exponent labels e) (wings labels))
  long : Edge hG labels lower (middle (exponent labels e) (wings labels))
    (bottom (exponent labels e) (wings labels))
  base : Edge hG labels reflect (bottom (exponent labels e) (wings labels))
    (bottom (exponent labels e) (-wings labels))
  top : Edge hG labels (w.move C) (sorted (exponent labels e) (wings labels))
    (sorted (exponent labels e) (-wings labels))
  reorder' : Edge hG labels right (sorted (exponent labels e) (-wings labels))
    (middle (exponent labels e) (-wings labels))
  long' : Edge hG labels lower' (middle (exponent labels e) (-wings labels))
    (bottom (exponent labels e) (-wings labels))
  admissible : P₂.π.IsAdmissible
  length : P₂.π.HasFiniteLength

namespace Paths
variable {hG labels e} (D : Paths.{u,v} hG labels e C)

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

end Paths
end FlagSeries
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
