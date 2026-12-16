import Langlands.Ngo.GoodCharacteristic
import Langlands.Ngo.PrincipalTriple
import Langlands.GroupScheme.Lie.ElementCentralizer
import Langlands.GroupScheme.Rational.Characters
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Polynomial paths in centralizers of principal nilpotent elements -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

/-- Each geometric point of the centralizer of a conjugate of the pinned sum
can be joined to a point of the scheme-theoretic centre by a morphism from
the affine line inside that centralizer. -/
def PrincipalCentralizerContractionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ v : Lie.AffinePoints G k,
      let x := adjoint G k v (principalPlus p)
      ∀ g : Lie.AffinePoints G k, g ∈ (Lie.elementCentralizer G x.toMul).carrier _ →
        ∃ path : Lie.AffinePoints G (Polynomial k),
          path ∈ (Lie.elementCentralizer G x.toMul).carrier _ ∧
          Lie.affineMap G (Polynomial.aeval (1 : k)) path = g ∧
          Lie.affineMap G (Polynomial.aeval (0 : k)) path ∈ (center G).carrier _

end Langlands.Ngo
