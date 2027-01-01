import Langlands.Stabilization.Ordinary.Local.MarkedTwistTransport
import Langlands.Stabilization.Ordinary.Local.FullPlaceCopies
import Langlands.GroupScheme.Torus.SplittingDescentHelpers

/-! # Simultaneous globalization of copies of one marked local form -/

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Langlands.GroupScheme Langlands.GroupScheme.NumberFieldHasseKernel
open Langlands.GroupScheme.GaloisPointComparison Langlands.Galois Langlands.Endoscopy
open Langlands.Stabilization.Elliptic Langlands.Global
open scoped CategoryTheory.MonObj NumberField.LiesOver
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

section Towers

variable (F V K W : Type) [Field F] [Field V] [Field K] [Field W]
  [Algebra F V] [Algebra F K] [Algebra F W] [Algebra V W] [Algebra K W]
  [IsScalarTower F V W] [IsScalarTower F K W]

/-- Compare the pullbacks to the same field through the two intermediate fields. -/
noncomputable def copiedGroupIso (G : GroupScheme (Spec (CommRingCat.of F))) :
    baseChanged V W (baseChanged F V G) ≅ baseChanged K W (baseChanged F K G) :=
  (baseChangeFieldTowerIso F V W G).symm ≪≫ baseChangeFieldTowerIso F K W G

/-- The local form after extension from `V` to `W` matches the completed global
form over `W` on the marked torus. Their geometric charts differ by an inner action. -/
def MatchesMarkedTwistCopy [CharZero V] [CharZero W]
    {G A : GroupScheme (Spec (CommRingCat.of F))}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (q : G ⟶ A) (i : T.toGrp ⟶ G)
    (X : MarkedLocalTwist V (T := LocalTorusComparison.atField F V T)
      ((GroupScheme.baseChange (baseMap F V)).map q) ((GroupScheme.baseChange (baseMap F V)).map i))
    {H : GroupScheme (Spec (CommRingCat.of K))} (j : baseChanged F K T.toGrp ⟶ H)
    (e : baseChanged W (AlgebraicClosure W) (baseChanged K W H) ≅
      baseChanged W (AlgebraicClosure W) (baseChanged K W (baseChanged F K G))) : Prop :=
  let D := GroupScheme.baseChange (baseMap F K)
  let B := GroupScheme.baseChange (baseMap K W)
  let C := GroupScheme.baseChange (baseMap V W)
  let R := CommAlgCat.of W (AlgebraicClosure W)
  ∃ (emb : AlgebraicClosure V →ₐ[V] AlgebraicClosure W)
    (f : B.obj H ≅ C.obj X.J) (hq : IsAdjointQuotient (B.map (D.map q)))
    (z : (B.obj (D.obj A)).affinePoints R),
    B.map j ≫ f.hom = (copiedGroupIso F V K W T.toGrp).inv ≫ C.map X.k ∧
    ∀ y : (B.obj H).affinePoints R,
      twistChart W _ (extendTwistChart emb X.l ≪≫
        (GroupScheme.baseChange (baseMap W (AlgebraicClosure W))).mapIso (copiedGroupIso F V K W G))
        ((B.obj H).affinePointsTarget f.hom R y) = hq.innerAction.act z (twistChart W _ e y)

end Towers

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Replicate a single twist at a full completion and find one global twist
realizing the copies on a proper subset of at least three full places. -/
def MarkedTwistCopiesStatement : Prop :=
  ∀ (F E : Type) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] (P : FullCompletion F E)
    (G A : GroupScheme (Spec (CommRingCat.of F))) (q : G ⟶ A), IsAdjointQuotient q →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G), IsMaximalTorus i →
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp →
    let V := P.v.adicCompletion F
    let B := GroupScheme.baseChange (baseMap F V)
    ∀ X : MarkedLocalTwist V (T := LocalTorusComparison.atField F V T) (B.map q) (B.map i),
    IsConnectedReductive X.J →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K) (_ : IsGalois F K)
      (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : Algebra K L)
      (_ : Algebra E L) (_ : IsScalarTower F K L) (_ : IsScalarTower F E L) (_ : IsGalois K L),
      let D := GroupScheme.baseChange (baseMap F K)
      let C := GroupScheme.baseChange (baseMap K (AlgebraicClosure K))
      let TK := LocalTorusComparison.atField F K T
      let W := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K
      IntermediateField.adjoin K (Set.range (algebraMap E L)) = ⊤ ∧
      Module.finrank K L = Module.finrank F E ∧
      IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap K L)).obj TK).toGrp ∧
      ∃ (S U : Finset (HeightOneSpectrum (𝓞 K))) (hq : IsAdjointQuotient (D.map q))
        (a : TwistedConjugacy.Cocycle Gal(AlgebraicClosure K/K) (GeometricPoints (D.obj A)))
        (H : GroupScheme (Spec (CommRingCat.of K))) (e : C.obj H ≅ C.obj (D.obj G)) (j : TK.toGrp ⟶ H),
        U ⊂ S ∧ U.card = 3 * Module.finrank F E ∧ 3 ≤ U.card ∧
        (∀ v ∈ S, ∃ Q : FullCompletion K L, Q.v = v ∧ P.IsCopy Q) ∧
        IsLocallyConstant a.val ∧ IsConnectedReductive H ∧
        IsAdjointTwist K (AlgebraicClosure K) hq a H e ∧
        IsMaximalTorus j ∧ C.map j ≫ e.hom = C.map (D.map i) ∧
        (X.b.val = 1 → H = D.obj G) ∧
        (∀ v ∉ U, TrivialTwistAt K (W v) ((PlaceEmbeddings.standard K).finite v)
          (D.obj G) H (D.obj A) a) ∧
        (∀ w : NumberField.InfinitePlace K, TrivialTwistAt K w.Completion
          ((PlaceEmbeddings.standard K).infinite w) (D.obj G) H (D.obj A) a) ∧
        ∀ (v : HeightOneSpectrum (𝓞 K)), v ∈ U → ∃ _ : v.asIdeal.LiesOver P.v.asIdeal,
          MatchesMarkedTwistCopy F (P.v.adicCompletion F) K (v.adicCompletion K) q i X j
            (completionChart (PlaceEmbeddings.standard K) (.inr v) e)

end Langlands.Stabilization.Ordinary.Local
