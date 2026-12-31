import Langlands.Endoscopy.LieGlobal.ToralDescent
import Langlands.Endoscopy.Weighted.CoverIntegrability

/-! # Torus centralizers and regularity over extension fields -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open GroupScheme Weighted.RationalLie

universe u

/-- For a connected reductive group the torus centralizer condition implies
full regularity. This regularity is preserved and reflected by field extension
followed by an automorphism of the extended group. -/
def ToralRegularityStatement : Prop :=
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (X : Additive (lieKernel G k)),
      (HasToralCentralizer X ↔ RegularTorus X) ∧
      ∀ (K : Type u) [Field K] [Algebra k K],
        let H := (GroupScheme.baseChange (algebraBaseMap k K)).obj G
        ∀ [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] (e : H ≅ H),
          RegularTorus X ↔ RegularTorus (Lie.targetMapLinear e.hom K
            (Additive.ofMul (Lie.kernelFieldExtension (K := K) G X.toMul)))

end Langlands.Endoscopy.LieGlobal
