import Langlands.Endoscopy.Weighted.KostantNormalization
import Langlands.Endoscopy.Weighted.GeometricLie
import Langlands.Endoscopy.TransferFactor.SplittingInvariant

/-! # The splitting invariant for a torus in Kostant position -/

namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Weighted TransferFactor
open scoped _root_.CategoryTheory.MonObj GeometricLie

universe u

private local instance affineBaseChange {F K : Type u} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

set_option maxHeartbeats 2000000 in
/-- The torus conjugated by the normalized Kostant lift has trivial
splitting invariant for the root values of the Cartan point. -/
def KostantSplittingInvariantStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [Infinite K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (d : GaloisPinningData F K G), IsRationalSplitting d →
    let q := d.toSplitPinning
    ∀ (t : RootPinning q.inclusion q.rootDatum q.base) (c : q.base.support → ℤ),
      (∀ a, t.rootVector a = (c a : K) • q.pinning.rootVector a) →
      let p : SplitPinning _ := {q with pinning := t}
      GoodCharacteristic K p.base → IsPrincipalExpansion p c →
      ∀ (z : RegularCartan p)
        (W : KostantChart (K ≃ₐ[F] K) (GeometricLie.Points K G) (Additive (lieKernel G K)) z),
        W.group = (Lie.affineBaseChangeEquiv F K G K).symm →
        ∀ (Y : GeometricLie.Fixed K G) (h : GeometricLie.Points K G),
          IsKostantValue p z.vector (W.lie Y.val) →
          IsNormalizedKostantLift p z.vector (W.lie Y.val) (W.group h) →
          ∀ {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G),
            IsMaximalTorus i →
            ∀ e : q.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T,
              IsConjugatingIso d i h e → ∀ A : splitCharacters F K T → Kˣ,
                (∀ j, A (transportedRoot d e j) = z.value j) →
                IsSplittingInvariant d i A 1

end Langlands.Endoscopy.Tempered
