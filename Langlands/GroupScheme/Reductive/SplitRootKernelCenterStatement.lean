import Langlands.GroupScheme.Reductive.Basic
import Langlands.GroupScheme.Torus.Weights
import Langlands.GroupScheme.Torus.Maximal
import Langlands.GroupScheme.Torus.KernelDiagonalizable
import Langlands.GroupScheme.Rational.Characters

/-! # The centre of a split connected reductive group is the common kernel of its roots -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- Conrad, *Reductive group schemes* (2014), Theorem 3.3.4 and its proof, pp. 98–99, over a
field: let `G` be a connected reductive group over a field `k` and `i : T ⟶ G` a split maximal
torus. A point `g` of `G` over any scheme `U` over `k` lies in the functorial centre `center G`
exactly when `g` is the image under `i` of a point `t` of `T` over `U` at which every root of `T`
in `G` (every nonzero weight of `T` on the Lie algebra of `G`) takes the value `1` in the global
units of `U`. -/
def SplitRootKernelCenterStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G),
    IsConnectedReductive G → IsSplitTorus T.toGrp → IsMaximalTorus i →
    ∀ (U : Over (Spec (CommRingCat.of k))) (g : U ⟶ G.X),
      g ∈ (center G).carrier U ↔
        ∃ t : U ⟶ T.X, t ≫ i.hom.hom = g ∧
          ∀ α ∈ roots i, characterLattice.pointCharacters T U t (.ofAdd α) = 1

end Langlands.GroupScheme
