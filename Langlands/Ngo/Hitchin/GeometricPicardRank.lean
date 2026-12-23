import Langlands.Ngo.Hitchin.UnframedPicardModel
import Langlands.Ngo.Hitchin.FramingProjection

/-! # Affine rank and the pointed cameral defect on a geometric fibre -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
universe u v w z
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard Langlands.AbelianScheme
open scoped Langlands.Ngo.Local

namespace Langlands.Ngo.Hitchin
attribute [local instance] finite_weylGroup

/-- On a chart of the regular base, the geometric defect computes the affine
rank of the unframed group and characterizes every rank level. At a regular
mark the affine rank increases by the dimension of the marking group. -/
def GeometricPicardRankStatement : Prop :=
  UnframedPicardPremise.{u} →
  ∀ (k : Type u) [Field k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    {ι : Type v} [Finite ι] {M : Type u} {N : Type z} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
    {P : RootDatum ι M N} [P.IsReduced] (β : P.Base), GoodCharacteristic k β →
  ∀ {Θ : Type w} [Group Θ] [Finite Θ] {ρ : EtaleRightTorsor X.left Θ} {act : Θ →* P.Aut}
    (B : ToralTwist X.hom ρ act) {δ : ToralDilation k P} (E : B.Dilation δ)
    (H : B.Weyl) (R : Over X.left) [IsFinite R.hom] [Etale R.hom]
    (s : ρ.F.obj (op R)) (F : DeckSections R H.group (weylAction act)),
    (∀ Z : Over X.left, Function.Bijective fun f : Z ⟶ R => ρ.F.map f.op s) →
    (∀ θ : Θ, ρ.F.map (F.deck θ).asIso.hom.op s =
      ρ.act s (LocallyConstant.const R.left θ⁻¹)) →
    (∀ w : P.weylGroup, F.coord w = H.chart s (ConstantFinite.point R w)) →
  ∀ (D : LineBundle X.left) (A : Over (Spec (.of k))) (a : Parameter X (E.twistedBase D) A)
    (σ : SchemeAction H.group (E.twistedSpace D)) (hπ : σ.IsInvariant (E.twistedCover D)),
    (∀ (Z : Over X.left) (r : LineFrame D Z) (w : Z ⟶ H.group.X) (x : Z ⟶ E.twistedSpace D),
      let τ := scalarTwist (Dilation.ofGm E.spaceAction) D
      τ.chart r (σ.act w x) = H.action.act w (τ.chart r x)) →
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    let rs := E.twistedRegular D
    let U := regularBase X rs a
    let Δ := cameralDelta X rs a σ (E.twistedCover D) hπ R F (deckCharacterAction act)
    ∀ (J₀ : CommGroupScheme (E.twistedBase D).left) [Smooth J₀.X.hom] [IsAffineHom J₀.X.hom]
      (Z : Scheme.{u}) (r : Z ⟶ U.left), DeltaExtensionInvariant U.left Δ →
    ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ Z),
      let b := z ≫ r
      let p := FramedFibre.special rs a b
      let t := b ≫ U.hom
      let Y := Over.mk (projection X (Over.mk t))
      let J := testCentralizer X J₀ (regularParameter X rs a) (Over.mk b)
      ∀ (K : CommGroupScheme Y.left) (j : J ⟶ K),
        CameralPicardDiscs E p j → HasPicardDiscProduct X t j →
        FiniteEtaleSections Y K → HasLocallyConstantSections Y K →
        ∀ Q : UnframedPicardRepresentation Y K, ProperNeutralPicard Q →
          (∃ h : ∃ d, HasGlobalDefect Y j d, globalDefect Y j h = Δ Ω b) ∧
          HasPicardAffineRank Y J (Δ Ω b) ∧
          (∀ d : ℕ, z (IsLocalRing.closedPoint Ω) ∈
            pointedAnisotropicDeltaStratum r (deltaAtPoint _ Δ) d ↔ HasPicardAffineRank Y J d) ∧
          ∀ L : UnframedPicardRepresentation Y J, FiniteEtalePicardReduction j L Q ∧
            ∃ a₀ : ℕ, HasChevalleyRanks L.group a₀ (Δ Ω b) ∧
              ∀ x : Over.mk t ⟶ X, mark X x (IsLocalRing.closedPoint Ω) ∈ regularOpen X rs p →
              ∀ E' : RigidifiedRepresentation X J₀ p x, HasFramingProjection X J₀ p x L E' ∧
                ∃ n : ℕ, SmoothOfRelativeDimension n (markedGroup X J₀ p x).X.hom ∧
                  HasChevalleyRanks E'.group a₀ (n + Δ Ω b)

end Langlands.Ngo.Hitchin
