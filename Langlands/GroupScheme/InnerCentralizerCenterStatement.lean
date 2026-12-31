import Langlands.GroupScheme.GaloisCocycle
import Langlands.GroupScheme.Rational.TorusCentralizer
import Langlands.GroupScheme.Rational.Characters
import Langlands.GroupScheme.KillingPositiveIndexTransport

/-! # Centers of corresponding centralizers under an inner twist -/

universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme
open GaloisCocycle
open scoped Lie.FieldLie

/-- An identification over a finite Galois extension matching the two torus
maps, with discrepancies inner in the centralizer, identifies their centralizers
locally and the centers of those centralizers over the base. The latter
identification preserves the two ambient Killing forms on tangent vectors. -/
def InnerCentralizerCenterStatement : Prop :=
  ∀ {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    {G H M N Z W : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] [IsAffineHom Z.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of K))} (ν : T.toGrp ⟶ G) (m : T.toGrp ⟶ H)
    (i : M ⟶ G) (j : N ⟶ H) (z : Z ⟶ M) (w : W ⟶ N),
    (torusCentralizer ν).IsRepresentedBy i → (torusCentralizer m).IsRepresentedBy j →
    (center M).IsRepresentedBy z → (center N).IsRepresentedBy w →
    ∀ (φ : LocalGroupIso G H (cover K L)),
      (∀ {U : Over (Spec (CommRingCat.of K))} (a : U ⟶ cover K L) (t : U ⟶ T.X),
        φ.toFun a (t ≫ ν.hom.hom) = t ≫ m.hom.hom) →
      (∀ σ : L ≃ₐ[K] L, ∃ g : cover K L ⟶ G.X,
        g ∈ (torusCentralizer ν).carrier (cover K L) ∧
        ∀ {U : Over (Spec (CommRingCat.of K))} (a : U ⟶ cover K L) (x : U ⟶ G.X),
          φ.toFun a ((a ≫ g) * x * (a ≫ g)⁻¹) = φ.toFun (a ≫ arrow K L σ) x) →
      ∃ (ψ : LocalGroupIso M N (cover K L)) (d : Z ≅ W),
        (∀ {U : Over (Spec (CommRingCat.of K))} (a : U ⟶ cover K L) (x : U ⟶ M.X),
          ψ.toFun a x ≫ j.hom.hom = φ.toFun a (x ≫ i.hom.hom)) ∧
        (∀ {U : Over (Spec (CommRingCat.of K))} (a : U ⟶ cover K L) (x : U ⟶ Z.X),
          ψ.toFun a (x ≫ z.hom.hom) = x ≫ d.hom.hom.hom ≫ w.hom.hom) ∧
        ∀ x y : Additive (lieKernel Z K),
          let f := Lie.targetMapLinear (z ≫ i) K
          let g := Lie.targetMapLinear (d.hom ≫ w ≫ j) K
          killingForm K (Additive (lieKernel G K)) (f x) (f y) =
            killingForm K (Additive (lieKernel H K)) (g x) (g y)

end Langlands.GroupScheme
