import Langlands.Endoscopy.CoTempered.FlagCoordinates
import Langlands.Endoscopy.CoTempered.FlagReversal
import Langlands.GroupScheme.Rational.RelativeCentralDirections

/-! # Split torus coordinates on the reflected flag -/

noncomputable section
open CategoryTheory AlgebraicGeometry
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

open Reversal
variable {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}

namespace Coordinate

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem dilation_reversed (y : Index b k → cocharacterLattice A) (c : Coordinate b k) :
    dilation (axes y) c.reversed = dilation y c := by
  cases c <;> simp [reversed, dilation, axes]

theorem degree_reversed (m : Index b k → ℤ) (hm : ∀ i : Fin b.val, m (.inl i.rev) = m (.inl i))
    (c : Coordinate b k) : degree m c.reversed = degree m c := by
  cases c <;> simp [reversed, degree, hm]

end Coordinate

namespace FlagTorus
variable (B : FlagTorus a j labels ρ)

/-- Record the signed axes in the translated character chart. -/
def reversed : FlagTorus a j (relabel labels) ρ where
  split := B.split
  central := B.central
  f := B.f
  diag := B.diag
  axis := axes B.axis
  pairs i d := by
    rw [relabel, Reversal.coefficient]
    cases d <;> simp [axes, B.pairs]
  same i h eq := B.same i h (by
    simpa only [relabel, Coordinate.reversed_reversed] using congrArg Coordinate.reversed eq)

omit [IsAffineHom G.X.hom] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Smooth G.X.hom] in
theorem reversed_direction (R : FlagRanks labels s) :
    B.reversed.direction R.relabeled = B.direction R :=
  sum_axes R.values B.axis

end FlagTorus

namespace FlagSeries
attribute [local instance] monoSplit monoFactor
variable {X Y : FlagSeries.{u,v} G b k} {C : FlagCompact G}

namespace Coordinates
variable (D : Coordinates.{u,v,w} X labels s ρ)

/-- Axis test for a move between flags. In the two coordinate systems
the same coefficient vector describes the target. -/
theorem matches_of_axes (f : X.Move Y C) (U : Coordinates.{u,v,w} Y labels t ρ)
    (θ : X.A ⟶ Y.A) (hθ : CommGroupScheme.groupHom θ ≫ Y.a = X.a ≫ f.i.hom)
    (ha : ∀ i, D.torus.axis i ≫ θ = U.torus.axis i) :
    D.Matches f U.ranks := by
  apply D.matches_of_direction f U.ranks U θ hθ
  change RealTorusSpace.cocharacterMapInt θ (D.torus.direction U.ranks) = _
  have h (i) : RealTorusSpace.cocharacterMapInt θ (D.torus.axis i) = U.torus.axis i := ha i
  simp only [FlagTorus.direction, map_sum, map_zsmul, h]

variable (r : X.Reflection) (C : FlagCompact G)

/-- Action of a representative on the positive block dilations. -/
structure Reverses (D : Coordinates.{u,v,w} X labels s ρ) (r : X.Reflection) where
  θ : X.A ⟶ X.A
  torus : CommGroupScheme.groupHom θ ≫ X.a = X.a ≫ r.i.hom
  action : ∀ i, D.torus.axis i ≫ θ = axes D.torus.axis i
  degree : ∀ i : Fin b.val, D.m (.inl i.rev) = D.m (.inl i)

namespace Reverses
variable {D r} (h : D.Reverses r)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [Smooth G.X.hom] in
include h in
theorem powers (j i : Index b k) :
    latticePairing X.A (rationalCharacters.equivCharacterLattice X.A
      (characterRestrict X.a (r.characters j))) (axes D.torus.axis i) =
        if i = j then D.m i else 0 := by
  rw [← h.action, ← D.powers j i, latticePairing_apply, latticePairing_apply, Category.assoc]
  have eq : h.θ ≫ rationalCharacters.equivCharacterLattice X.A
      (characterRestrict X.a (r.characters j)) =
      rationalCharacters.equivCharacterLattice X.A (characterRestrict X.a (X.δ j)) := by
    change rationalCharacters.equivCharacterLattice X.A (characterRestrict
      (CommGroupScheme.groupHom h.θ) (characterRestrict X.a (r.characters j))) = _
    rw [← AddMonoidHom.comp_apply, ← characterRestrict_comp, h.torus, characterRestrict_comp,
      AddMonoidHom.comp_apply, r.restrict]
  rw [eq]

/-- The same matrix weights and the same maximal split basis work for
the translated inducing representation. -/
def coordinates (h : D.Reverses r) :
    Coordinates.{u,v,w} (r.target C) (relabel labels) s ρ where
  torus := D.torus.reversed
  ranks := D.ranks.relabeled
  realizes := by
    change SubgroupFunctor.range X.p = Dynamic.parabolic
      (CommGroupScheme.groupHom (D.torus.reversed.direction D.ranks.relabeled) ≫ X.a ≫ X.l ≫ X.p)
    rw [D.torus.reversed_direction]
    exact D.realizes
  m := D.m
  nonzero := D.nonzero
  powers := h.powers
  I := D.I
  finite := D.finite
  basis := by
    have hy : (fun i => Coordinate.dilation (axes D.torus.axis) (relabel labels i)) =
        (fun i => Coordinate.dilation D.torus.axis (labels i)) :=
      funext fun i => Coordinate.dilation_reversed D.torus.axis (labels i)
    have hm : (fun i => (Coordinate.degree D.m (relabel labels i) : ℝ)) =
        (fun i => (Coordinate.degree D.m (labels i) : ℝ)) := by
      funext i
      rw [relabel, Coordinate.degree_reversed _ h.degree]
    letI := D.finite
    change BlockBasis X.r.data.i X.r.data.f (matrixWeight D.torus.f)
      (fun i => Coordinate.dilation (axes D.torus.axis) (relabel labels i))
      (fun i => (Coordinate.degree D.m (relabel labels i) : ℝ)) D.I
    rw [hy, hm]
    exact D.basis

include h in
theorem matches_reversal (T : FlagRanks labels t) (he : T.values = axes D.ranks.values) :
    D.Matches (r.move C) T := by
  apply D.matches_of_direction (r.move C) T (h.coordinates C) h.θ h.torus
  change RealTorusSpace.cocharacterMapInt h.θ (D.torus.direction T) =
    D.torus.reversed.direction D.ranks.relabeled
  have hy (i) : RealTorusSpace.cocharacterMapInt h.θ (D.torus.axis i) =
      axes D.torus.axis i := h.action i
  rw [D.torus.reversed_direction]
  simp only [FlagTorus.direction, map_sum, map_zsmul, hy, he, sum_axes]

include h in
/-- A vertical lift that preserves the original axes also preserves
their signed reversals. -/
theorem matches_vertical {U : Coordinates.{u,v,w} Y labels t ρ} {q : Y.Reflection}
    (kq : U.Reverses q) (f : (r.target C).Move (q.target C) C)
    (θ : X.A ⟶ Y.A) (hθ : CommGroupScheme.groupHom θ ≫ Y.a = X.a ≫ f.i.hom)
    (ha : ∀ i, D.torus.axis i ≫ θ = U.torus.axis i) :
    (h.coordinates C).Matches f U.ranks.relabeled := by
  apply (h.coordinates C).matches_of_axes f (kq.coordinates C) θ hθ
  intro i
  change RealTorusSpace.cocharacterMapInt θ (axes D.torus.axis i) = axes U.torus.axis i
  have hy (i) : RealTorusSpace.cocharacterMapInt θ (D.torus.axis i) = U.torus.axis i := ha i
  cases i <;> simp [axes, hy]

end Reverses
end Coordinates
end FlagSeries
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
