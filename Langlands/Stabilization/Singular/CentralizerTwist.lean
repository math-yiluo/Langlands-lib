import Langlands.Stabilization.Elliptic.RegularOrbitFiniteness

/-! # Restricting an inner twisting to rational point centralizers -/

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.Opposite GroupScheme Elliptic
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A geometric transporter between rational points restricts the inner twisting
on all tests, with the conjugating element of each Galois discrepancy in the target
centralizer. -/
def CentralizerTwistStatement : Prop :=
  ∀ (F : Type) [Field F] (J G P I : GroupScheme (Spec (CommRingCat.of F)))
    (j : P ⟶ J) (i : I ⟶ G) (y : SectionPoints F J) (x : SectionPoints F G),
    (J.pointCentralizer y).IsRepresentedBy j → (G.pointCentralizer x).IsRepresentedBy i →
    ∀ (e : InnerIdentification J G) (g : Lie.AffinePoints G (AlgebraicClosure F)),
      g * e.ψ.toFun (𝟙 _) (extendSection F J (AlgebraicClosure F) y) * g⁻¹ =
        extendSection F G (AlgebraicClosure F) x →
      ∃ r : InnerIdentification P I,
        (∀ (V : Over (Spec (CommRingCat.of F)))
          (a : V ⟶ (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F (AlgebraicClosure F))))
          (z : V ⟶ P.X),
          r.ψ.toFun a z ≫ i.hom.hom = (a ≫ g) * e.ψ.toFun a (z ≫ j.hom.hom) * (a ≫ g)⁻¹) ∧
        ∀ (σ : Gal(AlgebraicClosure F/F)) (u : Lie.AffinePoints G (AlgebraicClosure F)),
          (∀ w : Lie.AffinePoints J (AlgebraicClosure F),
            Lie.affineMap G σ.toAlgHom (e.ψ.toFun (𝟙 _) w) =
              u * e.ψ.toFun (𝟙 _) (Lie.affineMap J σ.toAlgHom w) * u⁻¹) →
          ∃ v : Lie.AffinePoints I (AlgebraicClosure F),
            v ≫ i.hom.hom = Lie.affineMap G σ.toAlgHom g * u * g⁻¹ ∧
            ∀ z : Lie.AffinePoints P (AlgebraicClosure F),
              Lie.affineMap I σ.toAlgHom (r.ψ.toFun (𝟙 _) z) =
                v * r.ψ.toFun (𝟙 _) (Lie.affineMap P σ.toAlgHom z) * v⁻¹

end Langlands.Stabilization.Singular
