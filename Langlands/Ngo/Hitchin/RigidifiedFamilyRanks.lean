import Langlands.Ngo.Hitchin.CameralPicardRank
import Langlands.Ngo.Hitchin.UnframedPicardModel
import Langlands.Ngo.Hitchin.PicardFamilyRanks

/-! # Ranks of a rigidified family on the parameter scheme -/

noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.Ngo.Support

namespace Langlands.Ngo.Hitchin

/-- The marking over a composite test, with the structure map associated
as in `testParameter`. -/
def restrictedMark {B : Scheme.{u}} {X U S : Over B}
    (p : S ⟶ U) (x : S ⟶ X) {Z : Scheme.{u}} (z : Z ⟶ S.left) :
    (Over.map U.hom).obj (Over.mk (z ≫ p.left)) ⟶ X :=
  Over.homMk (z ≫ x.left) (by
    change (z ≫ x.left) ≫ X.hom = (z ≫ p.left) ≫ U.hom
    rw [Category.assoc, Category.assoc, Over.w, Over.w])

/-- On a family with a finite étale bound for sections on geometric fibres,
unframed ranks and dimensions of the marked groups determine the affine
dimension strata of the rigidified presentation on every pullback. -/
def RigidifiedFamilyRanksStatement : Prop :=
  ∀ {k : Type u} [Field k] (X : Over (Spec (.of k))) {U S : Over (Spec (.of k))}
    {C : Over X.left} (J : CommGroupScheme C.left) [IsAffineHom J.X.hom] [Smooth J.X.hom]
    (c : Parameter X C U) (p : S ⟶ U) (x : S ⟶ X)
    (E : RigidifiedRepresentation X J ((Over.pullback X.hom).map p ≫ c) x)
    (d r : ℕ), SmoothOfRelativeDimension d E.group.X.hom →
    ∀ Δ : GeometricDeltaFunction U.left, DeltaExtensionInvariant U.left Δ →
    (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ S.left),
      let T := Over.mk (z ≫ p.left)
      let Y := testCurve X U T
      let Jz := testCentralizer X J c T
      HasPicardAffineRank Y Jz (Δ Ω (z ≫ p.left)) ∧ SectionsEmbedInFiniteEtale Y Jz ∧
        SmoothOfRelativeDimension r (markedGroup X J (testParameter X c T)
          (restrictedMark p x z)).X.hom) →
    (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ S.left),
      let T := Over.mk (z ≫ p.left)
      let a := testParameter X c T
      let y := restrictedMark p x z
      ∃ R : RigidifiedRepresentation X J a y,
        R.group = (CommGroupScheme.baseChange z).obj E.group ∧
          ∀ P : UnframedPicardRepresentation (testCurve X U T) (testCentralizer X J c T),
            HasFramingProjection X J a y P R) ∧
    (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ S.left),
      let m := Δ Ω (z ≫ p.left)
      ∃ a, a + m = d - r ∧ a + m + r = d ∧
        ∀ b t, HasChevalleyRanks ((CommGroupScheme.baseChange z).obj E.group) b t ↔
          b = a ∧ t = r + m) ∧
    (∀ y : S.left, ∀ t, HasAffineDimensionAt E.group y t ↔
      t = r + deltaAtPoint _ Δ (p.left y)) ∧
    ∀ (T : Scheme.{u}) (q : T ⟶ S.left) (n : ℕ),
      affineDimensionStratum ((CommGroupScheme.baseChange q).obj E.group) (r + n) =
        pointedAnisotropicDeltaStratum (q ≫ p.left) (deltaAtPoint _ Δ) n

end Langlands.Ngo.Hitchin
