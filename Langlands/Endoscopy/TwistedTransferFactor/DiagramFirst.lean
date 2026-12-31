import Langlands.Endoscopy.TwistedTransferFactor.GeometricTerms
import Langlands.Endoscopy.TwistedTransferFactor.CanonicalFirst
import Langlands.Endoscopy.TwistedTransferFactor.DualIntertwining

/-! # Descent of the splitting term along a geometric diagram

Both `NormalizerAction` and `DiagramFirstStatement` use geometric data with the
torus correspondence. The normalizer condition involves the matrix datum
and the dual chart, so it remains a separate hypothesis.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer TransferFactor LocalDuality Parameter FixedTorus

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace GeometricDatum.Diagram

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {β : H ≅ H} {φ : J ≅ J}
  {N : NormData α β} {E : Auxiliary β φ} {p : N.Pairs E}

local notation "cb" => CommGroupScheme.baseChange (toAlgebraicClosure F)

/-- The conjugation action on the dual torus above the diagram realizes the Weil
 action on cocharacters of the connected centralizer. The lift over the inverse
 Weil element accounts for contravariance of the dual action. -/
def NormalizerAction (A : Diagram N E p) (M : GeometricDatum N E) : Prop :=
  ∀ w : WeilSide F, ∃ x ∈ M.datum.group, x.2 = w⁻¹ ∧
    let u := M.chart.g * x.1 * M.chart.g⁻¹
    (∃ (v : DualPoints N.chart.P.torus) (b : ComplexGL M.L.n),
      u = M.chart.jG v * b ∧ Commute b M.L.twist) ∧
    ∀ t, ∃ t', u * M.chart.jG t * u⁻¹ = M.chart.jG t' ∧
      ∀ y : cocharacterLattice ((cb).obj A.T), t' (.ofAdd (y ≫ A.j)) =
        t (.ofAdd (torusAction F (AlgebraicClosure F) A.T (weilProjection F w) y ≫ A.j))

/-- A transfer of the simply connected torus to the chart, with the same restriction
on the fixed subgroup as the diagram and compatible absolute and restricted data. -/
structure SplittingTransfer (A : Diagram N E p)
    {U : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom U.X.hom]
    [LocallyOfFiniteType U.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F (AlgebraicClosure F) U} {τ : U ≅ U} {B : TwistedPinning d τ}
    {θ : T ≅ T} {i : T.toGrp ⟶ U}
    {a : splitCharacters F (AlgebraicClosure F) T → (AlgebraicClosure F)ˣ}
    (X : SplittingFrame B θ i a) where
  f : (cb).obj T ⟶ N.chart.P.torus
  fixed : subgroup θ ⟶ A.T
  square : (cb).map (FixedTorus.inclusion θ) ≫ f = (cb).map fixed ≫ A.j
  twist : (cb).map θ.hom ≫ f = f ≫ N.chart.a.torusIso.hom
  index : d.rootIndex ≃ N.chart.P.rootIndex
  root : ∀ j, f ≫ N.chart.P.rootDatum.root (index j) = transportedRoot d X.e j
  coroot : ∀ j, (d.toSplitPinning.rootDatum.coroot j ≫ X.e.hom) ≫ f =
    N.chart.P.rootDatum.coroot (index j)
  data : ∀ j, A.restrict (index j) ∈ A.roots.R →
    (a (transportedRoot d X.e j) : AlgebraicClosure F) =
      A.fieldIso (A.roots.a (A.restrict (index j)) : A.roots.K)

end GeometricDatum.Diagram

/-- Transfer to the simply connected group gives a Galois-stable twisted class
and a unique first term. Changing the frame, extending the map differently off
the fixed subgroup or conjugating the dual coordinate by the torus preserves it. -/
def DiagramFirstStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {β : H ≅ H} {φ : J ≅ J}
    {N : NormData α β} {E : Auxiliary β φ} {p : N.Pairs E}
    (A : GeometricDatum.Diagram N E p) (M : GeometricDatum N E), A.NormalizerAction M →
    ∀ {U : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom U.X.hom]
    [LocallyOfFiniteType U.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F (AlgebraicClosure F) U} {τ : U ≅ U} {B : TwistedPinning d τ}
    {θ : T ≅ T} {i : T.toGrp ⟶ U}
    {a : splitCharacters F (AlgebraicClosure F) T → (AlgebraicClosure F)ˣ}
    {X : SplittingFrame B θ i a}, IsSimplyConnected U → ∀ R : A.SplittingTransfer X,
    let bc := CommGroupScheme.baseChange (toAlgebraicClosure F)
    let t := pullDual R.f M.chart.s
    GaloisModuloTwist (AlgebraicClosure F) θ t ∧ (∃! z, X.IsFirst t z) ∧
    ∀ (Y : SplittingFrame B θ i a) (f' : bc.obj T ⟶ N.chart.P.torus),
      bc.map (FixedTorus.inclusion θ) ≫ f' = bc.map R.fixed ≫ A.j →
      ∀ v s, M.chart.jG v * (M.chart.g * M.datum.s * M.chart.g⁻¹) * (M.chart.jG v)⁻¹ =
        M.chart.jG s * M.L.twist → ∀ z, X.IsFirst t z ↔ Y.IsFirst (pullDual f' s) z

end Langlands.Endoscopy.TwistedTransferFactor
