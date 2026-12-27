import Langlands.Ngo.Local.SpringerFlagDimension

/-! # A field of definition for an affine Springer flag above a regular lattice -/

universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Ngo.Local
open SpringerFlag

set_option maxHeartbeats 2000000 in
/-- Above the regular locus each fixed affine flag is defined over an
algebraically closed intermediate field of transcendence degree at most δ. -/
def RegularFlagBoundStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
    ∀ ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G, IsKostantSection p χ ε →
    ∀ a : DiscParameter K p, GenericRegular p a →
    ∀ [Module.Finite (PowerSeries K) (cameralAlgebra (discArc p a))],
    ∀ (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
      (x : (affineSpringer p b ε a).toFunctor.obj (CommAlgCat.of K Ω))
      (g : (loops G K).obj (CommAlgCat.of K Ω)),
      x ∈ Set.range ((springerDatum p b ε a).regularInclusion.app _) →
      FixedAbove p b a ε x g →
      ∃ (E : IntermediateField K Ω) (_ : IsAlgClosed E)
        (y : (affineSpringer p b ε a).toFunctor.obj (CommAlgCat.of K E))
        (h : (loops G K).obj (CommAlgCat.of K E)),
        Algebra.trdeg K E ≤ (lieDefectDimension (discArc p a) : Cardinal.{u}) ∧
        FixedAbove p b a ε y h ∧ SameFlag p ((loops G K).map (CommAlgCat.ofHom E.val) h) g

end Langlands.Ngo.Local

#check Langlands.Ngo.Local.RegularFlagBoundStatement
#print Langlands.Ngo.Local.RegularFlagBoundStatement
