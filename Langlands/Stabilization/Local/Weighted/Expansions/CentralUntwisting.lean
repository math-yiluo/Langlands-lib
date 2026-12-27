import Langlands.Stabilization.Local.Weighted.Expansions.Untwisting
import Langlands.GroupScheme.Torus.MaximalAmbient
import Langlands.GroupScheme.AffinePointTopology
import Langlands.GroupScheme.Rational.Characters
import Langlands.GroupScheme.SubgroupPreimageKernel
import Langlands.LocalField.PadicBridge

/-! # Central images and the rational untwisting extension -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

/-- The last construction of III.2.3 from the initial twisting extension
and a central torus mapping onto its quotient torus. -/
def CentralUntwistingStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    {G : Type u} [Group G] [TopologicalSpace G] {θ : G ≃* G}
    (H : GroupScheme (Spec (CommRingCat.of F.Carrier))) [IsAffine H.X.left]
    (Z D : CommGroupScheme (Spec (CommRingCat.of F.Carrier)))
    (z : Z.toGrp ⟶ H) (q : H ⟶ D.toGrp),
    IsTorus Z.toGrp → IsTorus D.toGrp → IsCentral z → Surjective (z ≫ q).hom.hom.left →
    let R := CommAlgCat.of (CommRingCat.of F.Carrier) F.Carrier
    letI : TopologicalSpace R := F.canonicalTopologicalData.topology
    letI := H.affinePointsTopologicalSpace R
    letI := affinePointsTopologicalSpace D.toGrp R
    ∀ A : TwistExtension θ (H.affinePoints R) (affinePoints D.toGrp R),
      A.q = H.affinePointsTarget q R →
      ∃ (P : GroupScheme (Spec (CommRingCat.of F.Carrier))) (f : P ⟶ D.toGrp)
        (hp : IsTorus P),
        letI := hp.isCommMonObj
        letI := P.affinePointsTopologicalSpace R
        let u := P.affinePointsTarget f R
        let W := torusPullback A.q u
        IsTorus (GroupScheme.kernel f) ∧ (∀ y, y ∈ u.range ↔ A.GeneratedAt y) ∧
        IsClosed (W : Set (H.affinePoints R × P.affinePoints R)) ∧
        (∃ e : (SubgroupPreimage.groupScheme q f).affinePoints R ≃* W,
          ∀ x, (e x).val = (x ≫ (SubgroupPreimage.inclusion q f).hom.hom,
            x ≫ (SubgroupPreimage.projection q f).hom.hom)) ∧
        ∃ B : TwistExtension θ W (P.affinePoints R),
          (∀ g, (B.i g).val = (A.i g, 1)) ∧ (∀ h, B.q h = h.val.2) ∧ B.t.val.1 = A.t ∧
          B.Untwists

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.CentralUntwistingStatement
