import Langlands.GroupScheme.SectionTwistConstraints
import Langlands.GroupScheme.TorsorTwistCoherence

/-! # Coherence laws for twists of quotient objects -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.ActionStabilizer

open FppfTorsor FppfTorsor.TwistBaseChange
attribute [local instance] TwistBaseChange.action

/-- The formulas on representatives imply naturality of the unit and
associator and the triangle and pentagon for the groupoid action. -/
def SectionTwistCoherenceStatement : Prop :=
  ∀ {S : Scheme.{u}} {G : GroupScheme S} {Z C T : Over S}
    [b : ModObj G.X Z] (χ : Z ⟶ C) (ε : C ⟶ Z) [IsCommMonObj (fibreGroup b ε).X]
    (f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b) (c : T ⟶ C),
    let H := (baseChange c.left).obj (fibreGroup b ε)
    let F := QuotientObject.Fiber G Z T
    let Tw := SectionTorsorTwist χ ε f c
    (∀ {I I' : FppfTorsor H} {A A' : F} (U : Tw I A) (U' : Tw I' A')
      (s : 𝟙_ (Over T.left) ⟶ I.X) (e : I ⟶ I') (v : A ⟶ A')
      (l : A ⟶ U.B) (l' : A' ⟶ U'.B) (m : U.B ⟶ U'.B),
      U.IsUnit s l → U'.IsUnit (s ≫ e.iso.hom) l' → U.IsMap U' e v m →
      l ≫ m = v ≫ l') ∧
    (∀ {P Q P' Q' : FppfTorsor H} {A A' : F}
      (K : ContractedProduct P Q) (W : Tw K.Q A) (U : Tw Q A) (V : Tw P U.B)
      (K' : ContractedProduct P' Q') (W' : Tw K'.Q A') (U' : Tw Q' A') (V' : Tw P' U'.B)
      (u : P ⟶ P') (u' : Q ⟶ Q') (v : A ⟶ A') (m : W.B ⟶ W'.B)
      (n : U.B ⟶ U'.B) (r : V.B ⟶ V'.B) (a : W.B ⟶ V.B) (a' : W'.B ⟶ V'.B),
      W.IsMap W' (K.map K' u u') v m → U.IsMap U' u' v n → V.IsMap V' u n r →
      IsTwistAssociator K W U V a → IsTwistAssociator K' W' U' V' a' →
      m ≫ a' = a ≫ r) ∧
    (∀ {P I : FppfTorsor H} {A : F} (K : ContractedProduct P I)
      (W : Tw K.Q A) (U : Tw I A) (V : Tw P U.B) (D : Tw P A)
      (s : 𝟙_ (Over T.left) ⟶ I.X) (l : A ⟶ U.B)
      (m : D.B ⟶ W.B) (n : D.B ⟶ V.B) (a : W.B ⟶ V.B),
      U.IsUnit s l → D.IsMap W (K.rightUnitHom s) (𝟙 A) m →
      D.IsMap V (𝟙 P) l n → IsTwistAssociator K W U V a → m ≫ a = n) ∧
    ∀ {P Q R : FppfTorsor H} {A : F}
      (K : ContractedProduct P Q) (B : ContractedProduct K.Q R)
      (C' : ContractedProduct Q R) (D : ContractedProduct P C'.Q)
      (W : Tw B.Q A) (W' : Tw D.Q A) (U : Tw R A) (V : Tw K.Q U.B)
      (M : Tw C'.Q A) (N : Tw Q U.B) (L : Tw P M.B) (O : Tw P N.B)
      (a : W.B ⟶ V.B) (a' : V.B ⟶ O.B) (m : W.B ⟶ W'.B)
      (b' : W'.B ⟶ L.B) (d : M.B ⟶ N.B) (n : L.B ⟶ O.B),
      IsTwistAssociator B W U V a → IsTwistAssociator K V N O a' →
      W.IsMap W' (K.associator B C' D) (𝟙 A) m →
      IsTwistAssociator D W' M L b' → IsTwistAssociator C' M U N d →
      L.IsMap O (𝟙 P) d n → a ≫ a' = m ≫ b' ≫ n

end Langlands.GroupScheme.ActionStabilizer
