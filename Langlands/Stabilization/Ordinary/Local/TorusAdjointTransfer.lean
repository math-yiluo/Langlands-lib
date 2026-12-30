import Langlands.Stabilization.Ordinary.Local.TorusAdjointForm
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # A simultaneous adjoint twist and maximal torus embedding -/

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Langlands.GroupScheme Langlands.GroupScheme.NumberFieldHasseKernel
open Langlands.GroupScheme.GaloisPointComparison Langlands.Galois Langlands.Endoscopy
open Langlands.Stabilization.Elliptic Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Local

/-- Local triviality of the adjoint cocycle together with its consequences for the form. -/
def TrivialTwistAt (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    (b : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)
    (G H A : GroupScheme (Spec (CommRingCat.of F)))
    (a : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (GeometricPoints A)) : Prop :=
  IsLocallyTrivialAt A L b a ∧ Nonempty (baseChanged F L G ≅ baseChanged F L H) ∧
    (IsQuasiSplit G → IsQuasiSplit (baseChanged F L H))

/-- The local torus classes come from a single torus cocycle. Its image twists the
ambient group in coordinates that carry a rational maximal torus back to `i`. -/
def RealizesTorusTransfer (F : Type) [Field F] [NumberField F]
    {G A : GroupScheme (Spec (CommRingCat.of F))} {q : G ⟶ A} (hq : IsAdjointQuotient q)
    {T D : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G) (d : D.toGrp ⟶ A)
    (c : ∀ v : HeightOneSpectrum (𝓞 F), LocalTorusH1 F (v.adicCompletion F) D) : Prop :=
  let B := GroupScheme.baseChange (baseMap F (AlgebraicClosure F))
  ∃ (z : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (GeometricPoints D.toGrp))
    (a : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (GeometricPoints A))
    (H : GroupScheme (Spec (CommRingCat.of F))) (e : B.obj H ≅ B.obj G),
    IsLocallyConstant z.val ∧ IsLocallyConstant a.val ∧
    (∀ σ, a.val σ = affinePointsTarget D.toGrp d (CommAlgCat.of F (AlgebraicClosure F)) (z.val σ)) ∧
    (∀ v, IsFiniteComponent F D v (fun σ => geometricDiagonal F D.toGrp (z.val σ)) (c v)) ∧
    (∀ w, IsRealComponent F D w (fun σ => geometricDiagonal F D.toGrp (z.val σ)) 1) ∧
    IsConnectedReductive H ∧ IsAdjointTwist F (AlgebraicClosure F) hq a H e ∧
    (∃! j : T.toGrp ⟶ H, IsMaximalTorus (T := T) j ∧ B.map j ≫ e.hom = B.map i) ∧
    (c = 1 → H = G) ∧ (∀ v, IsTorusComponent F d a v (c v)) ∧
    (∀ v, c v = 1 → TrivialTwistAt F (v.adicCompletion F)
      ((PlaceEmbeddings.standard F).finite v) G H A a) ∧
    ∀ w : NumberField.InfinitePlace F, TrivialTwistAt F w.Completion
      ((PlaceEmbeddings.standard F).infinite w) G H A a

/-- Construct the maximal image torus in the adjoint group and transfer the original
maximal torus to an inner form realizing repeated classes in that image torus. -/
def TorusAdjointTransferStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G A : GroupScheme (Spec (CommRingCat.of F))) (q : G ⟶ A) (hq : IsAdjointQuotient q)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G), IsMaximalTorus i →
    ∃ (D : CommGroupScheme (Spec (CommRingCat.of F))) (p : T.toGrp ⟶ D.toGrp)
      (d : D.toGrp ⟶ A) (hd : IsMaximalTorus d),
      p ≫ d = i ≫ q ∧ Flat p.hom.hom.left ∧ Surjective p.hom.hom.left ∧
      LocallyOfFinitePresentation p.hom.hom.left ∧
      ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] [IsGalois F E],
        IsSplitTorus (baseChanged F E T.toGrp) →
        IsSplitTorus (baseChanged F E D.toGrp) ∧
        ∀ (P : FullCompletion F E) (x : LocalTorusH1 F (P.v.adicCompletion F) D)
          (S : Finset (HeightOneSpectrum (𝓞 F))), P.v ∈ S →
          (∀ v ∈ S, ∃ Q : FullCompletion F E, Q.v = v) →
          ∃ c : ∀ v : HeightOneSpectrum (𝓞 F), LocalTorusH1 F (v.adicCompletion F) D,
            c P.v = x ∧ (x = 1 → c = 1) ∧
            (∀ v ∈ S, SameTorusValues F D hd.1 P.v v x (c v)) ∧
            (∀ v ∉ S, c v = 1) ∧
            (orderOf x ∣ S.card ↔ RealizesTorusTransfer F hq i d c)

end Langlands.Stabilization.Ordinary.Local
