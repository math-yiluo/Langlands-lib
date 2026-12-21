import Langlands.Ngo.Local.AffineSpringerOrbit
import Langlands.Ngo.Local.DiscPicard

/-! # Dimension of the regular affine Springer fibre -/

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Local

set_option maxHeartbeats 1800000 in
/-- Ngô, Proposition 3.7.5, on a geometric disc with split group. The
Picard and regular Springer dimensions are computed on any presentations.
The local defect also gives a lower bound on the full Springer dimension. -/
def RegularSpringerDimensionStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
    ∀ ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G, IsKostantSection p χ ε →
    ∀ a : DiscParameter K p, GenericRegular p a →
    ∃ (c : SpringerComparison p b χ ε)
      (hf : Module.Finite (PowerSeries K) (cameralAlgebra (discArc p a))),
      letI := hf
      let δ := lieDefectDimension (discArc p a)
      let d := (↑(↑δ : ℕ∞) : WithBot ℕ∞)
      let P := c.picard a ⋙ forget CommGrpCat
      let R := (regularSpringer p b ε a).toFunctor
      (∃ D : IndSchemePresentation P, D.FiniteType) ∧
      (∃ D : IndSchemePresentation R, D.FiniteType) ∧
      (∀ D : IndSchemePresentation P, D.dim = d) ∧
      (∀ D : IndSchemePresentation R, D.dim = d) ∧
      (∀ D : IndSchemePresentation (affineSpringer p b ε a).toFunctor, d ≤ D.dim) ∧
      (∃ x, IsCameralLift (discArc p a) x) ∧
      ∀ x, IsCameralLift (discArc p a) x →
        ∃ hx : HasFreeOrbit (LaurentSeries K) (toralAction K p.rootDatum) x,
          2 * δ + cameralConductor p.rootDatum x hx = discriminantOrder (discArc p a)

end Langlands.Ngo.Local
