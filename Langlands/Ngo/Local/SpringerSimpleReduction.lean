import Langlands.Ngo.Local.RegularSpringerDimension
import Langlands.Ngo.Local.NonregularDimension

/-! # Affine Springer fibres over a disc with at most simple discriminant -/

universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Local

set_option maxHeartbeats 2400000 in
/-- Discriminant order at most one forces the affine Springer functor to be
one regular Picard orbit. In the geometric case the defect and dimension
vanish, and the conductor equals the discriminant order. -/
def SpringerSimpleReductionStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    (c : SpringerComparison p b χ ε), GoodCharacteristic k p.base →
    ∀ a : DiscParameter K p, (discArc p a (rootDiscriminant K p.rootDatum)).order ≤ 1 →
    let i := (springerDatum p b ε a).regularInclusion
    let F := (affineSpringer p b ε a).toFunctor
    GenericRegular p a ∧ (∀ A, Function.Bijective (i.app A)) ∧
    (∃ e : c.picard a ⋙ forget CommGrpCat ≅ F,
      ∀ (A : CommAlgCat.{u} K) (j j' : (c.picard a).obj A),
        e.hom.app A (j * j') = ((c.action a).action A).smul j (e.hom.app A j')) ∧
    complementDimension (K := K) i = ⊥ ∧
    ∀ [IsAlgClosed K],
      ∃ hf : Module.Finite (PowerSeries K) (cameralAlgebra (discArc p a)),
        letI := hf
        lieDefectDimension (discArc p a) = 0 ∧
        (∃ M : IndSchemePresentation F, M.FiniteType) ∧
        (∀ M : IndSchemePresentation F, M.dim = 0 ∧ complementDimension (K := K) i < M.dim) ∧
        (∃ x, IsCameralLift (discArc p a) x) ∧
        ∀ x, IsCameralLift (discArc p a) x →
          ∃ hx : HasFreeOrbit (LaurentSeries K) (toralAction K p.rootDatum) x,
            cameralConductor p.rootDatum x hx = discriminantOrder (discArc p a)

end Langlands.Ngo.Local
