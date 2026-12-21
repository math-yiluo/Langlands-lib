import Langlands.Ngo.Local.NonregularDimension
import Langlands.Ngo.Local.RegularSpringerDimension

/-! # Full dimension and the zero-dimensional affine Springer fibre -/

universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Local

set_option maxHeartbeats 1800000 in
/-- The dimension of the full fibre is the maximum of the defect and
the dimension of the nonregular complement. A strict drop gives equality
with the defect and forces a zero-dimensional fibre to be regular. -/
def SpringerDimensionStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
    ∀ ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G, IsKostantSection p χ ε →
    ∀ a : DiscParameter K p, GenericRegular p a →
    ∃ hf : Module.Finite (PowerSeries K) (cameralAlgebra (discArc p a)),
      letI := hf
      let d := (↑(↑(lieDefectDimension (discArc p a)) : ℕ∞) : WithBot ℕ∞)
      let i := (springerDatum p b ε a).regularInclusion
      let r := complementDimension (K := K) i
      let F := (affineSpringer p b ε a).toFunctor
      (∃ M : IndSchemePresentation F, M.Projective) ∧
      ∀ M : IndSchemePresentation F,
        M.dim = max d r ∧ (r < M.dim ↔ r < d) ∧
        (r < M.dim → M.dim = d ∧
          (M.dim = 0 → ∀ A, Function.Bijective (i.app A)))

end Langlands.Ngo.Local
