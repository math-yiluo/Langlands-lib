import Langlands.Stabilization.Ordinary.Local.AdjointTwistCompletion
import Langlands.Stabilization.Ordinary.Local.TorusAdjointForm
import Langlands.Stabilization.Elliptic.LocalTorusTransport

/-! # Comparing an adjoint twist at a finite place with a given local pair -/

open AlgebraicGeometry CategoryTheory IsDedekindDomain NumberField
open Langlands.GroupScheme Langlands.GroupScheme.NumberFieldHasseKernel
open Langlands.GroupScheme.GaloisPointComparison Langlands.Galois Langlands.Endoscopy
open Langlands.Stabilization.Elliptic Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Local

/-- The prescribed component in torus cohomology detects when an inner comparison
of the completed global form with a local form identifies the specified embeddings. -/
def TorusAdjointAtPlaceStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G A : GroupScheme (Spec (CommRingCat.of F))) (q : G ⟶ A) (hq : IsAdjointQuotient q)
    (T D : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
    (p : T.toGrp ⟶ D.toGrp) (d : D.toGrp ⟶ A),
    IsMaximalTorus i → IsMaximalTorus d → Surjective p.hom.hom.left → p ≫ d = i ≫ q →
    ∀ (a : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (GeometricPoints A))
      (H : GroupScheme (Spec (CommRingCat.of F)))
      (e : baseChanged F (AlgebraicClosure F) H ≅ baseChanged F (AlgebraicClosure F) G)
      (j : T.toGrp ⟶ H),
      IsConnectedReductive H → IsAdjointTwist F (AlgebraicClosure F) hq a H e →
      let B := GroupScheme.baseChange (baseMap F (AlgebraicClosure F))
      B.map j ≫ e.hom = B.map i →
      ∀ (v : HeightOneSpectrum (𝓞 F)) (x : LocalTorusH1 F (v.adicCompletion F) D),
        IsTorusComponent F d a v x →
        let L := v.adicCompletion F
        let K := AlgebraicClosure L
        let R := CommAlgCat.of L K
        let V := GroupScheme.baseChange (baseMap F L)
        let C := GroupScheme.baseChange (baseMap L K)
        let ev := completionChart (PlaceEmbeddings.standard F) (.inr v) e
        ∃ hv : IsAdjointQuotient (V.map q),
          ∀ (b : TwistedConjugacy.Cocycle Gal(K/L) ((V.obj A).affinePoints R))
            (J : GroupScheme (Spec (CommRingCat.of L)))
            (l : C.obj J ≅ C.obj (V.obj G)) (k : V.obj T.toGrp ⟶ J),
            IsLocallyConstant b.val → IsAdjointTwist L K hv b J l →
            IsMaximalTorus (T := LocalTorusComparison.atField F L T) k →
            C.map k ≫ l.hom = C.map (V.map i) →
            ((∃ (w : TwistedConjugacy.Cocycle Gal(K/L) ((V.obj D.toGrp).affinePoints R))
                (hw : IsLocallyConstant w.val),
                lcClass w hw = LocalTorusComparison.classEquiv F L D x ∧
                ∀ σ, (V.obj D.toGrp).affinePointsTarget (V.map d) R (w.val σ) = b.val σ) ↔
              ∃ (f : V.obj H ≅ J) (t : (V.obj A).affinePoints R), V.map j ≫ f.hom = k ∧
                ∀ y : (V.obj H).affinePoints R,
                  twistChart L K l ((V.obj H).affinePointsTarget f.hom R y) =
                    hv.innerAction.act t (twistChart L K ev y))

end Langlands.Stabilization.Ordinary.Local
