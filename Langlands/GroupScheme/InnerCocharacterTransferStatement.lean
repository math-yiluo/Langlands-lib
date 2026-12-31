import Langlands.GroupScheme.Rational.QuasiSplitInnerForm
import Langlands.GroupScheme.GaloisCocycle
import Langlands.GroupScheme.Rational.IsotropicTwistSplitLineTransport
import Langlands.GroupScheme.Dynamic.BaseChange

/-! # Transport of a cocharacter to a quasi-split inner form -/

universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme
open GaloisCocycle

/-- A cocharacter transfers to one dominant for a prescribed rational Borel.
The local identification can be chosen so its Galois discrepancies are
conjugations by points of the cocharacter centralizer. -/
def InnerCocharacterTransferStatement : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K] {G : GroupScheme (Spec (CommRingCat.of K))}
    (q : QuasiSplitInnerForm G) {B : GroupScheme (Spec (CommRingCat.of K))}
    (j : B ⟶ q.model), IsGeometricBorelSubgroup j →
    ∀ (m : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G),
      ∃ (ν : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ q.model)
        (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L) (_ : IsGalois K L)
        (φ : LocalGroupIso q.model G (cover K L)),
        SubgroupFunctor.range j ≤ Dynamic.parabolic ν ∧
        (∀ {Z : Over (Spec (CommRingCat.of K))} (a : Z ⟶ cover K L) (t : Z ⟶ (Gm _).X),
          φ.toFun a (t ≫ ν.hom.hom) = t ≫ m.hom.hom) ∧
        ∀ σ : L ≃ₐ[K] L, ∃ g : cover K L ⟶ q.model.X,
          g ∈ (torusCentralizer ν).carrier (cover K L) ∧
          ∀ {Z : Over (Spec (CommRingCat.of K))} (a : Z ⟶ cover K L) (x : Z ⟶ q.model.X),
            φ.toFun a ((a ≫ g) * x * (a ≫ g)⁻¹) = φ.toFun (a ≫ arrow K L σ) x

end Langlands.GroupScheme
