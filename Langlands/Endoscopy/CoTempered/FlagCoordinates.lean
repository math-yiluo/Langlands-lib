import Langlands.Endoscopy.CoTempered.OrderedFlagPath
import Langlands.Endoscopy.CoTempered.FlagTorus
import Langlands.GroupScheme.Dynamic.PresentationComparison

/-! # From diagonal torus coordinates to the edges of the flag diagram -/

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
  {labels : Fin N → Coordinate b k} {s t : Fin N → ℤ}
  {ρ : MatrixRepresentation G (Fin N)}

open BlockOrders
universe w

namespace FlagTorus
variable {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  (B : FlagTorus a j labels ρ) (hG : IsConnectedReductive G) [Mono ρ.hom.hom]
  (R : FlagRanks labels s)

local notation "D₀" => B.model hG R

/-- The vertex of the diagram whose parabolic is determined by `R`. -/
def node (δ : Index b k → rationalCharacters M)
    (π : SmoothRep.{0,u,v} ℂ (parabolicLeviPointSubgroup (D₀).p (D₀).l)) :
    FlagSeries.{u,v} G b k where
  A := A
  M := M
  P := (D₀).P
  p := (D₀).p
  l := (D₀).l
  a := a
  r := B.presentation hG R
  δ := δ
  π := π

/-- Keep the same diagonalization and axes on the model's composite. -/
def onModel : FlagTorus a ((D₀).l ≫ (D₀).p) labels ρ where
  split := B.split
  central := by rw [(D₀).comp]; exact B.central
  f := B.f
  diag := B.diagonal hG R
  axis := B.axis
  pairs := B.pairs
  same := B.same

end FlagTorus

namespace Coordinate
variable {A : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Signed dilation corresponding to the matrix position. -/
def dilation (y : Index b k → cocharacterLattice A) : Coordinate b k → cocharacterLattice A
  | .pos i => y (.inl i)
  | .neg i => -y (.inl i)
  | .res i => y (.inr i)
  | .dual i => -y (.inr i)
  | .zero => 0

/-- At a zero weight the scale can be any nonzero number. -/
def degree (m : Index b k → ℤ) : Coordinate b k → ℤ
  | .pos i | .neg i => m (.inl i)
  | .res i | .dual i => m (.inr i)
  | .zero => 1

theorem degree_ne_zero {m : Index b k → ℤ} (hm : ∀ i, m i ≠ 0) (c : Coordinate b k) :
    degree m c ≠ 0 := by
  cases c <;> simp only [degree] <;> first | apply hm | exact one_ne_zero

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem dilation_pair (y : Index b k → cocharacterLattice A)
    (m : Index b k → ℤ) (c : Coordinate b k) (ξ : characterLattice A) (j : Index b k)
    (h : ∀ i, latticePairing A ξ (y i) = if i = j then m i else 0) :
    latticePairing A ξ (dilation y c) = degree m c * Valuations.coefficient c j := by
  cases c <;> simp [dilation, degree, map_neg, h, Valuations.coefficient, Pi.single_apply,
    eq_comm, mul_ite] <;> split <;> simp

end Coordinate

namespace FlagSeries
attribute [local instance] monoSplit monoFactor

variable {C : FlagCompact G} {X Y : FlagSeries.{u,v} G b k}
  (hG : IsConnectedReductive G)

/-- A coordinate system at a source vertex. The determinant test is
made on one positive dilation for each block, independently of signs. -/
structure Coordinates (X : FlagSeries.{u,v} G b k) (labels : Fin N → Coordinate b k)
    (s : Fin N → ℤ) (ρ : MatrixRepresentation G (Fin N)) where
  torus : FlagTorus X.a (X.l ≫ X.p) labels ρ
  ranks : FlagRanks labels s
  realizes : SubgroupFunctor.range X.p = Dynamic.parabolic
    (CommGroupScheme.groupHom (torus.direction ranks) ≫ X.a ≫ X.l ≫ X.p)
  m : Index b k → ℤ
  nonzero : ∀ j, m j ≠ 0
  powers : ∀ j i, latticePairing X.A (rationalCharacters.equivCharacterLattice X.A
    (characterRestrict X.a (X.δ j))) (torus.axis i) = if i = j then m i else 0
  I : Type w
  [finite : Fintype I]
  basis : BlockBasis X.r.data.i X.r.data.f (matrixWeight torus.f)
    (fun i => Coordinate.dilation torus.axis (labels i))
    (fun i => (Coordinate.degree m (labels i) : ℝ)) I

/-- Only the scalar ratio and compact orbit mass of an arrow. -/
structure Scale (X : FlagSeries.{u,v} G b k) (C : FlagCompact G) where
  mass : ℝ≥0
  nonzero : mass ≠ 0
  num : unramifiedRegularFunctions (X.series C).ν
  den : unramifiedRegularFunctions (X.series C).ν
  regular : ∃ x, den.val ((X.series C).χ x) ≠ 0

namespace Coordinates
variable (D : Coordinates.{u,v,w} X labels s ρ) (f : X.Move Y C) (T : FlagRanks labels t)

local notation "ξ₀" => CommGroupScheme.groupHom (D.torus.direction T) ≫ X.a ≫ X.l ≫ X.p
local notation "p₁" => Y.p ≫ (G.innerIso f.g).inv
local notation "l₁" => f.i.hom ≫ Y.l

/-- The supplied target is the dynamic parabolic of the transported
cocharacter. This condition only involves subgroup functors. -/
def Matches (D : Coordinates.{u,v,w} X labels s ρ) (f : X.Move Y C) (T : FlagRanks labels t) : Prop :=
  SubgroupFunctor.range Y.p = Dynamic.parabolic
    ((CommGroupScheme.groupHom (D.torus.direction T) ≫ X.a ≫ X.l ≫ X.p) ≫ (G.innerIso f.g).hom)

/-- Verify the target parabolic by transporting the block cocharacter
through the Levi isomorphism on the split component. -/
theorem matches_of_direction {N' : ℕ} {labels' : Fin N' → Coordinate b k} {s' : Fin N' → ℤ}
    {ρ' : MatrixRepresentation G (Fin N')} (U : Coordinates.{u,v,w} Y labels' s' ρ')
    (θ : X.A ⟶ Y.A) (hθ : CommGroupScheme.groupHom θ ≫ Y.a = X.a ≫ f.i.hom)
    (he : D.torus.direction T ≫ θ = U.torus.direction U.ranks) : D.Matches f T := by
  unfold Matches
  rw [U.realizes, ← he]
  change Dynamic.parabolic ((CommGroupScheme.groupHom (D.torus.direction T) ≫
    CommGroupScheme.groupHom θ) ≫ Y.a ≫ Y.l ≫ Y.p) = _
  rw [Category.assoc, ← Category.assoc (CommGroupScheme.groupHom θ), hθ,
    Category.assoc X.a, f.hi]
  simp only [Category.assoc]

def source : FlagOrder X.p X.l X.a D.torus.f s :=
  FlagOrder.ofAffine s D.torus.f _ D.realizes 0 1 zero_lt_one
    (fun i => by rw [one_mul, zero_sub, FlagTorus.direction_pair])

def pulled (h : D.Matches f T) : FlagOrder (p₁) (l₁) X.a D.torus.f t := by
  have he := (Dynamic.range_eq_parabolic_comp_iso_iff Y.p ((ξ₀) ≫ (G.innerIso f.g).hom)
    (G.innerIso f.g).symm).mpr h
  change SubgroupFunctor.range (p₁) = Dynamic.parabolic
    (((ξ₀) ≫ (G.innerIso f.g).hom) ≫ (G.innerIso f.g).inv) at he
  rw [Category.assoc (ξ₀), Iso.hom_inv_id, Category.comp_id] at he
  have hp : SubgroupFunctor.range (p₁) = Dynamic.parabolic
      (CommGroupScheme.groupHom (D.torus.direction T) ≫ X.a ≫ (l₁) ≫ (p₁)) := by
    rw [← Valuations.pointLift_commonLevi f.g f.i f.hi]
    exact he
  exact FlagOrder.ofAffine t D.torus.f _ hp 0 1 zero_lt_one
    (fun i => by rw [one_mul, zero_sub, FlagTorus.direction_pair])

/-- Build the full integral input for an edge from the signed coordinates,
a parabolic comparison and the normalization scale. -/
def edge [Mono ρ.hom.hom] (h : D.Matches f T) (c : Scale X C) : OrderedEdge hG labels f s t := by
  letI := D.finite
  letI : Fintype (relativeWeylGroup X.r.data.i) :=
    @Fintype.ofFinite _ (hG.finite_relativeWeylGroup X.r.data.i X.r.isCompatible.maximalSplit)
  let r' := FlagTorus.pullbackPresentation hG D.torus.split Y.r.isCompatible.parabolic
    Y.r.isCompatible.levi f.g f.i
  refine ⟨ρ, inferInstance, r', ?_, c.mass, c.nonzero, c.num, c.den, c.regular⟩
  exact OrderedDiagonalBlocks.ofOrders X.r r' hG s t D.torus.f D.torus.diag D.source (D.pulled f T h)
    (fun i => Coordinate.dilation D.torus.axis (labels i))
    (fun i => Coordinate.degree D.m (labels i)) (fun i => (labels i).degree_ne_zero D.nonzero)
    (fun i j => Coordinate.dilation_pair D.torus.axis D.m (labels i) _ j (D.powers j))
    (D.basis.dual D.torus.split.1.isSplitSubtorus.1 X.r.isCompatible.maximalSplit.isSplitSubtorus.1)

end Coordinates
end FlagSeries
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
