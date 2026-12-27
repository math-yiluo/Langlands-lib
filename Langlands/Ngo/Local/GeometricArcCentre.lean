import Langlands.Ngo.Local.PinnedCentrePoints
import Langlands.Ngo.KostantCentralizerComponents

/-! # Central representatives of components after a geometric extension -/

noncomputable section
universe u w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.ActionStabilizer
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open scoped CategoryTheory.MonObj HenselianComponents

namespace Langlands.Ngo.Local

set_option autoImplicit false
set_option maxHeartbeats 1400000 in
/-- The central sections in transported coordinates meet all components upon
reduction, even when the geometric field differs from the pinning field. -/
def GeometricArcCentreStatement : Prop :=
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
    ∀ ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G, IsKostantSection p χ ε →
    ∀ (D : BasedDatum.{w,u,u}) (e : RootPairing.Equiv p.rootDatum D.datum)
      {K R : Type u} [Field K] [IsAlgClosed K] [Algebra k K] [CommRing R] [Algebra R K]
      (a : Spec (.of R) ⟶ (toralBase k p.rootDatum).left) (u : Spec (.of R) ⟶ Spec (.of K)),
      a ≫ (toralBase k p.rootDatum).hom = u ≫ Spec.algebraMap k K →
      Spec.algebraMap R K ≫ u = 𝟙 _ →
      let J := regularCentralizer b ε
      let H := (baseChange a).obj J
      ∀ [Smooth H.X.hom] [IsAffineHom H.X.hom],
      ∃ sec : (Multiplicative (D.X ⧸ Q D) →* Kˣ) → rationalPoints H,
        Function.Surjective (reductionComponent K H ∘ sec) ∧
        ∀ ψ, ∃ t : Lie.AffinePoints p.torus.toGrp K,
          t ≫ p.inclusion.hom.hom ∈ (center G).carrier _ ∧
          (baseChangeBasePointsEquiv a J (sec ψ) ≫
            (regularCentralizerInclusion b ε).hom.hom).left ≫
              pullback.fst G.X.hom (toralBase k p.rootDatum).hom =
            u ≫ (t ≫ p.inclusion.hom.hom).left ∧
          ∀ m, SplitCharacterPoint.value m t = ψ (.ofAdd ((Q D).mkQ (e.weightEquiv m)))

end Langlands.Ngo.Local
