import Langlands.Ngo.Hitchin.PicardAffineRank
import Langlands.AbelianScheme.ChevalleyRankSemicontinuity
import Langlands.Ngo.Hitchin.RigidifiedComponents
import Langlands.Ngo.DeltaStrata
import Langlands.Ngo.Support.DeltaRegularity

/-! # Affine dimension strata of a family of Picard presentations -/

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.Ngo.Support

namespace Langlands.Ngo.Hitchin

/-- If a chart computes the unframed affine rank on geometric fibres,
any smooth group family presenting those fibres with constant relative
dimension `r` has the shifted affine dimension strata on every pullback. -/
def PicardFamilyRanksStatement : Prop :=
  ∀ {B : Scheme.{u}} (X : Over B) {U : Over B} {C : Over X.left}
    (J : CommGroupScheme C.left) [IsAffineHom J.X.hom] [Smooth J.X.hom]
    (c : Parameter X C U) {S : Scheme.{u}} (p : S ⟶ U.left)
    (Δ : GeometricDeltaFunction U.left), DeltaExtensionInvariant U.left Δ →
    (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ S),
      let T := Over.mk (z ≫ p)
      HasPicardAffineRank (testCurve X U T) (testCentralizer X J c T) (Δ Ω (z ≫ p))) →
    ∀ (E : CommGroupScheme S) (d r : ℕ), SmoothOfRelativeDimension d E.X.hom →
    (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ S),
      let T := Over.mk (z ≫ p)
      let F := (CommGroupScheme.baseChange z).obj E
      ∃ (P : UnframedPicardRepresentation (testCurve X U T) (testCentralizer X J c T))
        (f : F.toGrp ⟶ P.group.toGrp),
        IsAffineHom f.hom.hom.left ∧ SmoothOfRelativeDimension r f.hom.hom.left) →
    (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ S),
      let m := Δ Ω (z ≫ p)
      ∃ a, a + m = d - r ∧ a + m + r = d ∧
        ∀ b t, HasChevalleyRanks ((CommGroupScheme.baseChange z).obj E) b t ↔
          b = a ∧ t = r + m) ∧
    (∀ x : S, ∀ t, HasAffineDimensionAt E x t ↔ t = r + deltaAtPoint _ Δ (p x)) ∧
    ∀ (T : Scheme.{u}) (q : T ⟶ S) (n : ℕ),
      affineDimensionStratum ((CommGroupScheme.baseChange q).obj E) (r + n) =
        pointedAnisotropicDeltaStratum (q ≫ p) (deltaAtPoint _ Δ) n

end Langlands.Ngo.Hitchin
