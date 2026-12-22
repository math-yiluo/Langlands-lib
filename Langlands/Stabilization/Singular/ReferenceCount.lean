import Langlands.Stabilization.Singular.EllipticMultiplicity
import Langlands.Stabilization.Singular.CentralizerTwist

/-! # A single multiplicity factor for every rational lift of the reference class -/

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme Elliptic
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The centralizer count in the adelic regrouping, with the two centralizer
factors computed on the reference group, uniformly over rational lifts. -/
def ReferenceCountStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (J G P D : GroupScheme (Spec (CommRingCat.of F)))
    (hJ : IsConnectedReductive J) (hG : IsConnectedReductive G)
    (hP : IsConnectedReductive P) (d : D ⟶ G),
    IsDerivedSubgroup d → IsSimplyConnected D →
    ∀ (e : InnerIdentification J G) (y : SectionPoints F J) (j : P ⟶ J),
      (J.pointCentralizer y).IsRepresentedBy j → IsElliptic hP hJ j →
      let z := ConjClasses.mk (e.ψ.toFun (𝟙 _) (extendSection F J (AlgebraicClosure F) y))
      (∀ (x : SectionPoints F G), ConjClasses.mk (extendSection F G (AlgebraicClosure F) x) = z →
        ∀ (I : GroupScheme (Spec (CommRingCat.of F))) (hI : IsConnectedReductive I) (i : I ⟶ G),
          (G.pointCentralizer x).IsRepresentedBy i → CocenterHasseDuality hG hI i d) →
      relativeTamagawa hG = relativeTamagawa hJ ∧ Finite (kottwitzGroup hP hJ j) ∧
      Elliptic.CentralizerCount F G z (relativeTamagawa hP : ℝ) (relativeTamagawa hG : ℝ)
        (Nat.card (kottwitzGroup hP hJ j))

end Langlands.Stabilization.Singular
