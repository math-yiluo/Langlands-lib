import Langlands.Endoscopy.Rigid.Global.QuadraticDuality

/-! # The ordinary specialization of global rigid duality and a quadratic example -/

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois LocalDuality
open QuadraticNormOne

universe u

/-- Global Tate–Nakayama with the local comparison in the ordinary case.
For the quadratic norm kernel the nontrivial localizations give a bijection
onto finite even sets of nonsplit places. -/
def OrdinaryDualityStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (ιF : PlaceEmbeddings F (AlgebraicClosure F))
    (B : Tower F), B.Admissible ιF →
    (∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (hS : IsTorus S.toGrp),
      ∃ N : OrdinaryTateMap ιF S, IsOrdinaryTate N ∧
        ∀ (v : Place F) (x : TorusPlusTor ιF (𝟙 S)),
          localOrdinaryTate S v hS (ordinaryH1Localization S ιF v (N x).toMul) =
            Multiplicative.ofAdd (ordinaryLatticeLocalization S ιF v hS x)) ∧
    (∀ (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E], Module.finrank F E = 2 →
      Function.Injective (globalParity (E := E) ιF) ∧
        ∀ b : Place F → ZMod 2, Allowed F E b ↔
          ∃ x : TorusH1 F (AlgebraicClosure F) (torus F E), globalParity ιF x = b)

end Langlands.Endoscopy.Rigid.Global
