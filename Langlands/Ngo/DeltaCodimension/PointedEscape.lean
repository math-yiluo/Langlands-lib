import Langlands.Ngo.DeckCharacterAction
import Langlands.Ngo.Hitchin.Curve
import Langlands.Ngo.Hitchin.Delta
import Langlands.Ngo.Hitchin.ToralLineTwist
import Langlands.Ngo.ToralTwistLinearization
import Langlands.Ngo.ToralTwistWeyl
import Langlands.Ngo.Hitchin.PointedAnisotropic
import Langlands.AlgebraicGeometry.SchemeCodimension

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.Picard
open scoped ENat

universe u v w z

namespace Langlands.Ngo.DeltaCodimension

open Hitchin

attribute [local instance] finite_weylGroup

local instance pointedSmoothCurve {k : Type u} [Field k] {X : Over (Spec (.of k))}
    [SmoothOfRelativeDimension 1 X.hom] : Smooth X.hom :=
  SmoothOfRelativeDimension.smooth 1 X.hom

/-- Escape of deficient codimensions on every open in the pointed Hitchin base,
including the pointed anisotropic open. -/
def PointedEscapeStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    (G : GroupScheme (Spec (.of k))) [IsAffineHom G.X.hom] (p : SplitPinning G),
    GoodCharacteristic k p.base →
    ∀ {ι : Type v} [Finite ι] {M : Type u} {M' : Type z} [AddCommGroup M] [AddCommGroup M']
      [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M']
      {P : RootDatum ι M M'} [P.IsReduced] (i : RootPairing.Equiv p.rootDatum P)
      {Θ : Type w} [Group Θ] [Finite Θ] {ρ : EtaleRightTorsor X.left Θ} {act : Θ →* P.Aut},
      PreservesPinningBase p i act →
      ∀ (B : ToralTwist X.hom ρ act) {δ : ToralDilation k P} (E : B.Dilation δ)
        (H : B.Weyl) (R : Over X.left) [IsFinite R.hom] [Etale R.hom]
        (s : ρ.F.obj (op R)) (F : DeckSections R H.group (weylAction act)),
        (∀ Z : Over X.left, Function.Bijective fun f : Z ⟶ R => ρ.F.map f.op s) →
        (∀ θ : Θ, ρ.F.map (F.deck θ).asIso.hom.op s =
          ρ.act s (LocallyConstant.const R.left θ⁻¹)) →
        (∀ w : P.weylGroup, F.coord w = H.chart s (ConstantFinite.point R w)) →
        ∀ b : ℕ, ∃ N : ℕ, ∀ D : LineBundle X.left, Nonempty (Curve.SquareRoot X D) →
          (N : ℤ) < Curve.degree X D →
          let C := E.twistedBase D
          let T := E.twistedSpace D
          let π := E.twistedCover D
          let rs := E.twistedRegular D
          ∀ (A : Over (Spec (.of k))) [LocallyOfFiniteType A.hom]
            (e : (schemeYoneda (Spec (.of k))).obj A ≅ base X C)
            (σ : SchemeAction H.group T) (hπ : σ.IsInvariant π),
            (∀ (Z : Over X.left) (r : LineFrame D Z) (w : Z ⟶ H.group.X) (x : Z ⟶ T),
              let τ := scalarTwist (Dilation.ofGm E.spaceAction) D
              τ.chart r (σ.act w x) = H.action.act w (τ.chart r x)) →
            let U := regularBase X rs (evaluation X e)
            let Δ := cameralDelta X rs (evaluation X e) σ π hπ R F (deckCharacterAction act)
            ∀ (x : A ⟶ X) (V : (pointedBase X rs (evaluation X e) π x).left.Opens),
              let q := V.ι ≫ forgetToRegular X rs (evaluation X e) π x
              let S := pointedAnisotropicDeltaStratum q (deltaAtPoint U.left Δ)
              (∀ d ≤ b, (d : ℕ∞) ≤ schemeCodim (S d)) ∧
                ∀ d : ℕ, schemeCodim (S d) < (d : ℕ∞) → b < d

end Langlands.Ngo.DeltaCodimension
