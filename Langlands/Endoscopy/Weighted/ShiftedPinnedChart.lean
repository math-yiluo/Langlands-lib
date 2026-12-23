import Langlands.Endoscopy.Weighted.DiagramInnerLeviRoots
import Langlands.Endoscopy.Weighted.DiagramPinnedTransport
import Langlands.Endoscopy.Weighted.ShiftedCoverTransfer
import Langlands.Endoscopy.Weighted.CoveringLevi.PinnedAlignment

/-! # A pinned Lie target from the coordinates of a shifted class -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie MulAction
open Nonstandard CentralProjection StableOrbit LieOrbitFactor LieTorusTwist TwistedConjugacy
open GaloisPointComparison LocalDuality Langlands.AlgebraicGeometry.PointTopology LieIntegralChart
open Ramification.Local Langlands.Ngo ClassFieldTheory.Local DiagramParameter
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie TensorProduct

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

namespace ShiftedClass

section Extension
variable {L K : Type} [Field L] [Field K] [Algebra L K]

/-- Extend the first factor of a tensor of Lie coordinates. -/
def extendCoordinates (L K : Type) [Field L] [Field K] [Algebra L K]
    (M : Type) [AddCommGroup M] : (L ⊗[ℤ] M) →ₗ[ℤ] K ⊗[ℤ] M :=
  LinearMap.rTensor M (algebraMap L K).toAddMonoidHom.toIntLinearMap

theorem extend_baseChange {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (f : M →ₗ[ℤ] N) (x : L ⊗[ℤ] M) :
    f.baseChange K (extendCoordinates L K M x) = extendCoordinates L K N (f.baseChange L x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c y => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem extend_toral (D : BasedDatum.{0,0,0}) (x : L ⊗[ℤ] D.Y) :
    diagramToralPoint D K (extendCoordinates L K D.Y x) =
      (algebraMap L K).toAddMonoidHom.toIntLinearMap.comp (diagramToralPoint D L x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c y =>
    apply LinearMap.ext
    intro χ
    change diagramToralPoint D K ((algebraMap L K c) ⊗ₜ[ℤ] y) χ =
      algebraMap L K (diagramToralPoint D L (c ⊗ₜ[ℤ] y) χ)
    rw [DiagramInnerClassProof.diagramToralPoint_tmul,
      DiagramInnerClassProof.diagramToralPoint_tmul, map_mul, map_intCast]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, LinearMap.comp_add]

end Extension

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {B : ShiftedClass M X}

/-- A finite splitting chart on the inner diagram. Compatibility with the
    shifted class is imposed on the two barred coordinates separately. -/
structure PinnedChart (B : ShiftedClass M X) (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) where
  L : Type
  [norm : NormedField L]
  [alg : Algebra F L]
  [zero : CharZero L]
  [ultra : IsUltrametricDist L]
  [complete : CompleteSpace L]
  [finite : FiniteDimensional F L]
  [gal : IsGalois F L]
  [incl : Algebra L (SeparableClosure F)]
  [tower : IsScalarTower F L (SeparableClosure F)]
  S : CommGroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffineHom S.toGrp.X.hom]
  R : DiagramRootChart B.I.lattice L S
  m : DiagramTorusMatch R
  q : DiagramTransferRoots R
  fold : DiagramFolding B.I.lattice
  coroot : ∀ k, B.I.lattice.e (M.datum.datum.coroot k) = B.g.datum.datum.coroot (B.I.ambient k)
  centralizer : ∀ j, (∀ y, (∀ σ, R.act σ y = y) → B.g.datum.datum.root' j y = 0) →
    j ∈ Set.range B.I.ambient
  U : LieTorusTwist M.datum (L ≃ₐ[F] L)
  Z : LiePinnedSplitting M U X T₀
  V : B.I.diagram.PinnedTransport R
  based : B.L.T.θ.indexEquiv '' B.L.D.simple = B.L.D.simple
  parameter : ∀ σ i, i ∈ B.L.D.simple → q.s (orbitSum (D := B.L.D) B.L.T.θ i) =
    q.s ((V.ambient σ).coweightEquiv.symm (orbitSum (D := B.L.D) B.L.T.θ i))
  matching : DiagramMatchingTori R Z.coord
  derived : extendCoordinates L (SeparableClosure F) B.b.datum.Y (m.u m.x) = B.u
  center : extendCoordinates L (SeparableClosure F) (centralLattice B.h.datum) (m.v m.y).1 = B.v

namespace PinnedChart

attribute [instance] norm alg zero ultra complete finite gal incl tower affine
variable (P : B.PinnedChart T₀)

/-- The Lie orbit and parameter on the actual covering torus of the class. -/
def target : CoveringLevi.PinnedLieTarget M X T₀ where
  L := P.L
  D := B.L.D
  D' := B.m.datum
  A := B.a.datum
  B := B.b.datum
  H := B.h.datum
  G := B.g.datum
  T := B.I.maps
  P := B.I.table
  C := B.I.lattice
  S := P.S
  R := P.R
  m := P.m
  c := B.I.leviRoots P.R P.coroot P.centralizer
  q := P.q
  h := P.fold
  U := P.U
  J := P.V.galois P.based P.parameter P.matching
  Z := P.Z

/-- Scalar extension in the derived and central coordinates gives exactly
    the toral point used in the Lie factor. -/
theorem point : B.I.point (B.L.barredPoint B.u B.v) = P.target.m.coverPoint := by
  rw [B.I.inner_point, ← P.derived, ← P.center]
  unfold DiagramTorusMatch.coverPoint DiagramTorusMatch.barred diagramBarredCoordinates
  rw [LinearMap.coprod_apply, extend_baseChange, extend_baseChange, ← map_add,
    extend_baseChange, extend_toral]
  rfl

theorem barred (σ : Gal(SeparableClosure F/F)) :
    P.target.J.b (σ.restrictNormal P.target.L) = (pinningStar B.h.pin σ).val :=
  P.V.barred P.based P.parameter P.matching σ

theorem origin : X ∈ stableToralClass M.pin P.target.m.coverPoint := P.point ▸ B.origin

end PinnedChart
end ShiftedClass

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology GeometricLie
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w w' k a b d s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace CoveringLevi

open CentralizerArrangement CentralizerArrangement.CoverCells
open CentralizerArrangement.CoverCells.Heights CentralizerArrangement.CoverCells.Heights.Measures

open Langlands.Endoscopy.Weighted.Unramified ActionOrbital
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {X₀ : Cv.Representatives.{0,v,w,k}} {n : ℕ} {J : Fin n → Type s}
  {Q : InducedRegular.{a,b,d,0,w',0} F} {B₀ : Alignment X₀ (Q := Q) (J := J)}
  {q : Q.L.rows.regular} {S : SurvivingClasses Q q J}
  {M₀ : DiagramPinned F (SeparableClosure F)} {Y₀ : Space M₀.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {Δ : CoveringLevi.PinnedLieTarget M₀ Y₀ T₀}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  {B₂ : ShiftedClass M₀ Y₀}

/-- Attach a presentation of the shifted class to its pinned Lie factor.
    The barred identification is the identity on the pinned root datum. -/
def PinnedAlignment.ofPinnedChart (D : B₂.PinnedChart T₀) (R : CoveringLevi.PinnedAlignment S B₀ D.target)
    (y : Fin n) (p : B₂.Presentation (B₀.R y) (fun z => R.vector (B₀.incl y z))) :
    R.ShiftedMatch y where
  shift := B₂
  point := D.point
  presentation := p
  identify := MulEquiv.refl _
  barred := D.barred

end CoveringLevi
end Langlands.Endoscopy.Weighted
