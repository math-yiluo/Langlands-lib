import Langlands.Ngo.Hitchin.PicardModification
import Langlands.Ngo.Hitchin.MarkedSplitCameral
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# A parameter and a splitting neighborhood along the marked section

The geometric square for the transition used in Ngô, Proposition 5.5.1.
The equation of its marked lift is tested on arbitrary schemes.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace Langlands.Ngo.Hitchin

/-- A modification square adapted to a closed mark, with one equation for
its lift to the étale piece and the resulting unit on the overlap. -/
structure MarkedModification {Z S : Scheme.{u}} (z : Z ⟶ S) (Q : ModificationSquare S) where
  complement : Set.range Q.U.hom = (Set.range z)ᶜ
  d : Z ⟶ Q.D.left
  cartesian : IsPullback d (𝟙 Z) Q.D.hom z
  t : Γ(Q.D.left, ⊤)
  equation : ∀ (Y : Scheme.{u}) (f : Y ⟶ Q.D.left),
    f.appTop t = 0 ↔ ∃ l : Y ⟶ Z, l ≫ d = f
  u : Γ(Q.K.left, ⊤)ˣ
  unit_eq : (u : Γ(Q.K.left, ⊤)) = Q.j.left.appTop t

/-- On the pointed parameter space the mark admits a modification square
on which both the regular toral lift and the outer frame extend, together
with a parameter cutting out the marked lift. -/
def PointedModificationSquareStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
    (A : Over (Spec (CommRingCat.of k))) (T C : Over X.left)
    (π : T ⟶ C) (rs : C.left.Opens) [Etale (π.left ∣_ rs)]
    (P : Over X.left) [Etale P.hom] (a : Parameter X C A)
    (x : Over.mk (𝟙 _) ⟶ X) (r : Spec (CommRingCat.of k) ⟶ P.left), r ≫ P.hom = x.left →
    let S := pointedSpace X rs a π x
    let c := pointedParameter X rs a π x
    let z := mark X (fixedMark X x S)
    ∃ (Q : ModificationSquare (family X S).left) (D : MarkedModification z Q)
      (b : Q.D.left ⟶ T.left) (w : Q.D.left ⟶ P.left),
      b ≫ π.left = Q.D.hom ≫ c.left ∧ Set.range (b ≫ π.left) ⊆ rs ∧
      w ≫ P.hom = Q.D.hom ≫ (family X S).hom ∧
      D.d ≫ b = pointedToralLift X rs a π x ∧ D.d ≫ w = S.hom ≫ r

end Langlands.Ngo.Hitchin
