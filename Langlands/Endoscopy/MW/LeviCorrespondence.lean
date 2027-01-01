import Langlands.Endoscopy.MW.LeviFixedAlignment
import Langlands.Endoscopy.MW.LeviInducedNorm
import Langlands.Endoscopy.MW.LeviNormalizer
import Langlands.Endoscopy.MW.LeviRelevance

/-! # The rational matching square of an endoscopic Levi embedding -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison SimultaneousTransfer SpaceNorm TwistedTransferFactor LeviNorm

attribute [local instance] geometricAffine
set_option maxHeartbeats 1100000

/-- Matching and relevance in rational coordinates along the two inclusions. -/
def LeviNorm.Comparison {F : Type} [Field F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} (A : LeviSpace α) [IsAffineHom A.M.X.hom]
    (R : Inclusion θ φ) (d : NormData A.origin.actM φ) (D' : NormData α θ) : Prop :=
  let L := A.normInclusion
  let n := d.chart
  let N := D'.chart
  Aligned L R n N ∧ Descends n ∧ Descends N ∧ Function.Injective R.rational ∧
  (∀ δ p, n.Related δ p → N.Related (R.geometric δ) (L.geometric p)) ∧
  (∀ δ p, D n δ p → (D N (R.rational δ) (L.rational p) ↔ StronglyRegular α (L.rational p))) ∧
  (Relevant n → Relevant N) ∧
  ∀ δ : rationalPoints J, TwistedSemisimple φ δ →
    (∀ q, D N (R.rational δ) q ↔ StronglyRegular α q ∧
      ∃ g m, (rationalTwist α).conj g q = L.rational m ∧ D n δ m) ∧
    ∀ m, StronglyRegular α (L.rational m) → A.CentralSplitStabilizer m →
      (D N (R.rational δ) (L.rational m) ↔ ∃ g p, A.Transports A g ∧
        (rationalTwist α).conj g (L.rational m) = L.rational p ∧ D n δ p)

/-- The geometric embedding with rational charts and comparison at all
fixed points of the endoscopic Levi space. -/
def LeviNorm.Correspondence {F : Type} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G}
    (A : LeviSpace α) (B : ParabolicPair H) [IsAffineHom A.M.X.hom] [IsAffineHom B.M.X.hom]
    (n : NormChart (geometricTwist A.origin.actM) (Iso.refl (geometricGroup B.M)))
    (N : NormChart (geometricTwist α) (Iso.refl (geometricGroup H)))
    (S : EndoscopicSpace n.P A.origin.actM B.M) (T : EndoscopicSpace N.P α H)
    (f : S.Points → T.Points) : Prop :=
  Realization n S ∧ Realization N T ∧ EmbeddingSquare A.normInclusion B.m n N S T f ∧
  ∀ a : S.Fixed, ∃ (b : T.Fixed) (φ : B.M ≅ B.M) (θ : H ≅ H)
      (d : NormData A.origin.actM φ) (D' : NormData α θ) (o : B.Origin θ) (R : Inclusion θ φ),
    b.val = f a.val ∧ S.AtPoint a φ ∧ T.AtPoint b θ ∧ AtFixed n S a φ d ∧ AtFixed N T b θ D' ∧
    o.z = 1 ∧ o.actM = φ ∧ IsSpaceChart θ φ B.m 1 (B.leviPoints θ) ∧ R.i = B.m ∧ R.z = 1 ∧
    (∀ U V, S.Restricts U → T.Restricts V → ∀ δ,
      f (U.chart a δ).val = (V.chart b (R.rational δ)).val) ∧ Comparison A R d D'

/-- Deduce the rational matching square for the specified embedding. -/
def LeviCorrespondenceStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G}
    (A : LeviSpace α) (B : ParabolicPair H) [IsAffineHom A.M.X.hom] [IsAffineHom B.M.X.hom]
    (n : NormChart (geometricTwist A.origin.actM) (Iso.refl (geometricGroup B.M)))
    (N : NormChart (geometricTwist α) (Iso.refl (geometricGroup H)))
    (S : EndoscopicSpace n.P A.origin.actM B.M) (T : EndoscopicSpace N.P α H)
    (f : S.Points → T.Points), FiniteGeometricOuterOrder α → Realization n S → Realization N T →
    EmbeddingSquare A.normInclusion B.m n N S T f → Correspondence A B n N S T f

end Langlands.Endoscopy.MW
