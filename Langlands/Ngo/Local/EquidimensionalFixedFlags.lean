import Langlands.Ngo.Local.SpringerFlagDimension

/-! # Integral affine charts for fixed affine flags -/

universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Ngo.Local
open SpringerFlag

set_option maxHeartbeats 2000000 in
/-- On algebraically closed fields each point of the chart gives one fixed
flag, recorded by all loop representatives, naturally and injectively. -/
def IsFixedFlagChart {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (b : SchemeAction G (Lie.vectorScheme G))
    (ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G) (a : DiscParameter K p)
    (A : CommAlgCat.{u} (CommRingCat.of K))
    (x : (affineSpringer p b ε a).toFunctor.obj A)
    (C : ∀ (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω],
      (A ⟶ CommAlgCat.of K Ω) → (loops G K).obj (CommAlgCat.of K Ω) → Prop) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (f : A ⟶ CommAlgCat.of K Ω),
    (∃ g, C Ω f g) ∧
    ∀ g, C Ω f g →
      FixedAbove p b a ε ((affineSpringer p b ε a).toFunctor.map f x) g ∧
      (∀ h, SameFlag p h g ↔ C Ω f h) ∧
      (∀ f', C Ω f' g → f = f') ∧
      ∀ (L : Type u) [Field L] [Algebra K L] [IsAlgClosed L] (i : Ω →ₐ[K] L),
        C L (f ≫ CommAlgCat.ofHom i) ((loops G K).map (CommAlgCat.ofHom i) g)

set_option maxHeartbeats 2000000 in
/-- The geometric fixed flags are covered by integral finite type charts
of one common dimension. -/
def EquidimensionalFixedFlagsStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
    ∀ ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G, IsKostantSection p χ ε →
    ∀ a : DiscParameter K p, GenericRegular p a →
    ∀ [Module.Finite (PowerSeries K) (cameralAlgebra (discArc p a))],
    ∃ d : ℕ, ∀ (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
      (y : (affineSpringer p b ε a).toFunctor.obj (CommAlgCat.of K Ω))
      (g : (loops G K).obj (CommAlgCat.of K Ω)), FixedAbove p b a ε y g →
      ∃ (A : CommAlgCat.{u} (CommRingCat.of K))
        (x : (affineSpringer p b ε a).toFunctor.obj A)
        (C : ∀ (L : Type u) [Field L] [Algebra K L] [IsAlgClosed L],
          (A ⟶ CommAlgCat.of K L) → (loops G K).obj (CommAlgCat.of K L) → Prop)
        (f : A ⟶ CommAlgCat.of K Ω),
        IsDomain A ∧ Algebra.FiniteType K A ∧ ringKrullDim A = d ∧
        IsFixedFlagChart p b ε a A x C ∧ C Ω f g

end Langlands.Ngo.Local

#check Langlands.Ngo.Local.EquidimensionalFixedFlagsStatement
#print Langlands.Ngo.Local.EquidimensionalFixedFlagsStatement
