import Langlands.Ngo.Local.RegularSpringerDimension
import Langlands.Ngo.Local.NonregularDimension

/-! # Regularity of zero-dimensional affine Springer fibres -/

universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Local

set_option maxHeartbeats 2600000 in
/-- Ngô, Corollary 3.7.2, with a criterion for dimension zero in terms
of the local defect and an equivariant description of the whole fibre. -/
def SpringerZeroDefectStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
    ∀ ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G, IsKostantSection p χ ε →
    ∀ a : DiscParameter K p, GenericRegular p a →
    ∃ hf : Module.Finite (PowerSeries K) (cameralAlgebra (discArc p a)),
      letI := hf
      let i := (springerDatum p b ε a).regularInclusion
      let F := (affineSpringer p b ε a).toFunctor
      (∃ M : IndSchemePresentation F, M.Projective ∧ M.FiniteType) ∧
      ∀ M : IndSchemePresentation F,
        (M.dim = 0 ↔ lieDefectDimension (discArc p a) = 0) ∧
        (M.dim = 0 →
          (∀ A, Function.Bijective (i.app A)) ∧
          complementDimension (K := K) i = ⊥ ∧
          ∀ c : SpringerComparison p b χ ε,
            ∃ e : c.picard a ⋙ forget CommGrpCat ≅ F,
              ∀ (A : CommAlgCat.{u} K) (j j' : (c.picard a).obj A),
                e.hom.app A (j * j') = ((c.action a).action A).smul j (e.hom.app A j'))

end Langlands.Ngo.Local

#check Langlands.Ngo.Local.SpringerZeroDefectStatement
