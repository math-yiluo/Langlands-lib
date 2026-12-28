import Langlands.Ngo.Local.RegularSpringerDimension
import Langlands.Ngo.Local.NonregularDimension

/-! # Affine Springer fibres away from the discriminant -/

universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Local

set_option maxHeartbeats 1800000 in
/-- With unit discriminant the full Springer functor is the regular Picard
orbit. Over an algebraically closed coefficient field its dimension is zero
and its nonregular complement has dimension bottom. -/
def SpringerGoodReductionStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    (c : SpringerComparison p b χ ε), GoodCharacteristic k p.base →
    ∀ a : DiscParameter K p, IsUnit (discArc p a (rootDiscriminant K p.rootDatum)) →
    let i := (springerDatum p b ε a).regularInclusion
    let F := (affineSpringer p b ε a).toFunctor
    Set.range a.left ⊆ toralRegular k p.rootDatum ∧ GenericRegular p a ∧
    (∀ A, Function.Bijective (i.app A)) ∧
    (∃ e : c.picard a ⋙ forget CommGrpCat ≅ F,
      ∀ (A : CommAlgCat.{u} K) (j j' : (c.picard a).obj A),
        e.hom.app A (j * j') = ((c.action a).action A).smul j (e.hom.app A j')) ∧
    complementDimension (K := K) i = ⊥ ∧
    ∀ [IsAlgClosed K],
      ∃ hf : Module.Finite (PowerSeries K) (cameralAlgebra (discArc p a)),
        letI := hf
        lieDefectDimension (discArc p a) = 0 ∧
        (∃ M : IndSchemePresentation F, M.FiniteType) ∧
        ∀ M : IndSchemePresentation F, M.dim = 0 ∧ complementDimension (K := K) i < M.dim

end Langlands.Ngo.Local
