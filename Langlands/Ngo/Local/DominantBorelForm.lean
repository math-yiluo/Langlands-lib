import Langlands.Ngo.ToralCentralizer

/-! # A Borel form with standard vanishing subsystem -/

universe u

open AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Ngo.Local

/-- A geometric Lie element can be conjugated into the positive Borel with
the roots vanishing on the toral part cut out by a dominant functional. -/
def DominantBorelFormStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ X : Additive (lieKernel G k),
    ∃ (v : Lie.AffinePoints G k) (ξ : lieKernel p.torus.toGrp k)
      (n : Additive (lieKernel G k)) (l : characterLattice p.torus →+ ℚ),
      adjoint G k v X = toralVector p ξ + n ∧
      n ∈ (⨆ i : {i : p.rootIndex // p.base.IsPos i},
        weightSpace p.inclusion (p.rootDatum.root i.val)) ∧
      (∀ i ∈ p.base.support, 0 ≤ l (p.rootDatum.root i)) ∧
      ∀ i, (Lie.characterValue (p.rootDatum.root i) ξ.val : DualNumber k).snd = 0 ↔
        l (p.rootDatum.root i) = 0

end Langlands.Ngo.Local
