import Langlands.Stabilization.Singular.GroupSignProduct
import Langlands.Stabilization.Geometric.Descent.Components

/-! # Signs of the neutral centralizers of elements -/

noncomputable section
namespace Langlands.Stabilization.Singular

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.GaloisPointComparison
open Geometric.Descent
open scoped _root_.CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The identity component of the represented full point centralizer. -/
abbrev neutralCentralizer {F : Type} [Field F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    (x : rationalPoints G) := identityComponent (fullCentralizer hG x).group

/-- Local sign of the connected centralizer. -/
def centralizerSign {F : Type} [Field F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    (x : rationalPoints G) : ℤˣ := groupSign F (neutralCentralizer hG x)

/-- Comparison with a supplied model, invariance under conjugacy, and
identification of the local neutral centralizer with the scalar extension
of the connected full centralizer. -/
def CentralizerSignStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F)))
    (hG : IsConnectedReductive G) (x : rationalPoints G),
    (∀ (I : GroupScheme (Spec (CommRingCat.of F))) (i : I ⟶ G),
      (G.pointCentralizer x).IsRepresentedBy i → IsConnectedReductive I →
      IsConnectedReductive (fullCentralizer hG x).group ∧ centralizerSign hG x = groupSign F I ∧
      (IsTorus I → centralizerSign hG x = 1)) ∧
    (IsConnectedReductive (fullCentralizer hG x).group →
      (∀ y : rationalPoints G, IsConj x y →
        IsConnectedReductive (fullCentralizer hG y).group ∧ centralizerSign hG y = centralizerSign hG x) ∧
      ∀ (K : Type) [Field K] [Algebra F K] [CharZero K]
        (H : GroupScheme (Spec (CommRingCat.of K))) (hH : IsConnectedReductive H)
        (e : baseChanged F K G ≅ H) (y : rationalPoints H),
        IsConj (rationalPoints.map e.hom (rationalExtend F K G x)) y →
        IsConnectedReductive (fullCentralizer hH y).group ∧
        Nonempty (baseChanged F K (fullCentralizer hG x).group ≅ neutralCentralizer hH y))

end Langlands.Stabilization.Singular
