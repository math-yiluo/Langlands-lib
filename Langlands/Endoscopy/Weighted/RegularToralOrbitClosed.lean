import Langlands.Endoscopy.Weighted.ToralOrbitClosed
import Langlands.Endoscopy.Weighted.GeometricLie
import Langlands.Ngo.ToralCentralizer

/-! # Closed rational adjoint orbits of geometrically regular toral Lie vectors -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.RationalLie

open GroupScheme MulAction
open scoped GroupScheme.Lie.FieldLie

universe u

attribute [local instance] actualDescentPointTop actualDescentLieTop

/-- Over some field extension `K` of `F`, a `G(K)`-conjugate of the extension of `x` is the
toral vector of a split pinning of `G_K` at a torus tangent vector whose values on all roots are
nonzero. -/
def IsRegularToral {F : Type u} [Field F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] (x : Space G) : Prop :=
  ∃ (K : Type u) (_ : Field K) (_ : Algebra F K)
    (p : SplitPinning ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (ξ : lieKernel p.torus.toGrp K),
    (∀ i, ((Lie.characterValue (p.rootDatum.root i) ξ.val : (DualNumber K)ˣ) :
      DualNumber K).snd ≠ 0) ∧
    ∃ g : GeometricLie.Points K G,
      GroupScheme.adjoint G K g (GeometricLie.extend K G x).val =
        Lie.kernelBaseChangeLinearEquiv F K G K (Ngo.toralVector p ξ)

/-- Closedness in the module topology of the rational adjoint orbit of a geometrically regular
toral Lie vector, over a nonarchimedean local field of either characteristic. -/
def RegularToralOrbitClosedStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom],
    IsConnectedReductive G →
    ∀ x : Space G, IsRegularToral G x → IsClosed (orbit (rationalPoints G) x)

end Langlands.Endoscopy.Weighted.RationalLie
