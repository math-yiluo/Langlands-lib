import Langlands.Ngo.Hitchin.MaximalMonodromy
import Langlands.Ngo.Hitchin.PointedMonodromy
import Langlands.Ngo.Hitchin.PointedSmoothLocus
import Langlands.Ngo.Hitchin.ToralWall

/-! # The greatest pointed stratum has full monodromy and Weyl inertia -/

noncomputable section

universe u v w z d

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard Langlands.Topology
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Hitchin

attribute [local instance] finite_weylGroup

/-- Ngô, Lemma 5.4.8. On the open of smooth cameral curves with connected
split curve, the marked pair attains its upper bound. The same holds on
the greatest pointed stratum. -/
def PointedMaximalStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    (D : LineBundle X.left), 2 * (Curve.genus X : ℤ) < Curve.degree X D →
    ∀ (Θ : Type v) [Group Θ] (ρ : EtaleRightTorsor X.left Θ)
      (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] (I : Type w) (N : Type z)
      [AddCommGroup N] (Q : RootDatum I M N) (f : X.left ⟶ Spec (CommRingCat.of R))
      (a : Θ →* Q.Aut) [Finite I] (B : ToralTwist f ρ a) (δ : ToralDilation R Q)
      (E : B.Dilation δ) (W : B.Weyl),
      let T := twistedBundle (.ofGm E.spaceAction) D
      HasSplitPresentation D T → ∀ (C : Over X.left), HasSplitPresentation D C →
      ∀ (π : T ⟶ C) [IsFinite π.left] [Flat π.left] [Surjective π.left]
        (rs : C.left.Opens) [Etale (π.left ∣_ rs)], Surjective (rs.ι ≫ C.hom) →
      ∀ (α : SchemeAction W.group T) (hπ : α.IsInvariant π), IsLineTwistedAction E D W α →
      ∀ (Γ : Type d) [Group Γ] [Finite Γ] (φ : Γ →* MulAut Q.weylGroup)
        (P : Over X.left) [IsFinite P.hom] [Etale P.hom] [Surjective P.hom]
        (F : DeckSections P W.group φ) (s : ρ.F.obj (op P)),
        (∀ w, F.coord w = W.chart s (ConstantFinite.point P w)) →
      ∀ (A : Over (Spec (CommRingCat.of k)))
        (e : (schemeYoneda (Spec (CommRingCat.of k))).obj A ≅ base X C)
        (x : Over.mk (𝟙 _) ⟶ X) (r : Spec (CommRingCat.of k) ⟶ P.left), r ≫ P.hom = x.left →
      ∀ (V : A.left.Opens), (V : Set A.left).Nonempty →
        (∀ b : Parameter X C (Over.mk (𝟙 (Spec (CommRingCat.of k)))),
          (classify X e b).left (IsLocalRing.closedPoint k) ∈ V →
          Smooth ((cameralCover X π b).hom ≫ (family X _).hom ≫ X.hom) ∧
          ConnectedSpace (splitCameralCover X P π b).left) →
        let c := evaluation X e
        let U := pointedSpace X rs c π x
        let H := (SemidirectProduct.rightHom : SemidirectProduct Q.weylGroup Γ φ →* Γ).ker
        ∀ (S : FrontierStratification U.left) (L : S.Index → Subgroup (SemidirectProduct
            Q.weylGroup Γ φ) × Subgroup (SemidirectProduct Q.weylGroup Γ φ)),
          IsPointedMonodromy X rs c π x F α hπ r S L →
          (∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ U,
            let b := (Over.pullback X.hom).map z ≫ pointedParameter X rs c π x
            (classify X e b).left (IsLocalRing.closedPoint k) ∈ V →
            L (S.label (z.left (IsLocalRing.closedPoint k))) = (H, ⊤)) ∧
          ∃ i, IsTop i ∧ L i = (H, ⊤)

end Langlands.Ngo.Hitchin
