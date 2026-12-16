import Langlands.Ngo.RegularCentralizerComponents
import Langlands.GroupScheme.GeometricComponents

/-! # Centre homomorphism on geometric component groups -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.GroupScheme.IdentityComponent Langlands.GroupScheme.Descent

namespace Langlands.Ngo

attribute [local instance] baseChangeAffine

/-- The field extension from a parameter field to the chosen algebraic closure,
regarded as a map of test schemes over the original field. -/
def geometricTestMap (k K : Type u) [Field k] [Field K] [Algebra k K] :
    (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (AlgebraicClosure K))) ⟶
      (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) :=
  (algSpec (CommRingCat.of k)).map
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k K (AlgebraicClosure K))).op

/-- Comparison with the component group homomorphism over a field of definition
when both groups over that field are smooth affine. The comparison is natural
without regularity, and the homomorphism is surjective in the regular case. -/
def RegularGeometricComponentMapStatement : Prop :=
  ∀ {k : Type u} [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (b : SchemeAction G (Lie.vectorScheme G)),
    Lie.RepresentsAdjoint G b →
    ∃ hb : center G ≤ b.kernel, ∀ {Z : GroupScheme (Spec (CommRingCat.of k))}
      (z : Z ⟶ G) (hz : IsSchemeTheoreticCenter z)
      (K : Type u) [Field K] [Algebra k K]
      (x : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ Lie.vectorScheme G)
      [sZ : Smooth ((GroupScheme.baseChange (algebraBaseMap k K)).obj Z).X.hom]
      [aZ : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj Z).X.hom]
      [sH : Smooth (fibreGroup b x).X.hom] [aH : IsAffineHom (fibreGroup b x).X.hom],
      let a := geometricTestMap k K
      let φ := @geometricComponentMap K _ _ sZ aZ _ sH aH (centerToFibre b x z hz hb)
      let e := pullbackComparison x.left a.left (a ≫ x).left rfl (stabilizerGroup b)
      let d := pullbackComparison (algebraBaseMap k K) a.left
        (algebraBaseMap k (AlgebraicClosure K)) a.w Z
      (∀ c, e.hom.hom.hom.left.continuous.connectedComponentsMap (φ c) =
        centerToFibreComponents b (a ≫ x) z hz hb
          (d.hom.hom.hom.left.continuous.connectedComponentsMap c)) ∧
      (∀ p : SplitPinning ((GroupScheme.baseChange
        (algebraBaseMap k (AlgebraicClosure K))).obj G),
        GoodCharacteristic (AlgebraicClosure K) p.base →
        topologicalKrullDim (fibreGroup b (a ≫ x)).X.left =
          (Module.finrank ℤ (characterLattice p.torus) : WithBot ℕ∞) →
        Function.Surjective φ)

end Langlands.Ngo

#check Langlands.Ngo.RegularGeometricComponentMapStatement
#print axioms Langlands.Ngo.RegularGeometricComponentMapStatement
