import Langlands.Stabilization.Ordinary.Local.MarkedTorusModel
import Langlands.Stabilization.Ordinary.Local.MarkedLeviCopies
import Langlands.GroupScheme.Torus.FiniteGaloisSplitMaximal

/-! # Globalizing a proper Levi pair with a locally given elliptic torus -/

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Langlands.GroupScheme Langlands.GroupScheme.NumberFieldHasseKernel
open Langlands.GroupScheme.GaloisPointComparison Langlands.Galois Langlands.Endoscopy
open Langlands.Stabilization.Elliptic Langlands.Global
open scoped CategoryTheory.MonObj NumberField.LiesOver
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

open LocalTorusComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

/-- A reference pair and its global inner twist. The chosen full places carry the
marked local pair, with another full place left over. The global pair splits over
the indicated compositum and its ambient group is quasisplit off the chosen set. -/
def GlobalizesMarkedLevi (F E : Type) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] (P : FullCompletion F E)
    {G A : GroupScheme (Spec (CommRingCat.of F))} (q : G ⟶ A)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (X : MarkedLocalTwist (P.v.adicCompletion F) (T := atField F (P.v.adicCompletion F) T)
      ((GroupScheme.baseChange (baseMap F (P.v.adicCompletion F))).map q)
      ((GroupScheme.baseChange (baseMap F (P.v.adicCompletion F))).map i))
    {Q N : GroupScheme (Spec (CommRingCat.of (P.v.adicCompletion F)))}
    (r : Q ⟶ X.J) (n : N ⟶ Q) (s : (atField F (P.v.adicCompletion F) T).toGrp ⟶ N) : Prop :=
  let V := P.v.adicCompletion F
  ∃ (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ T.toGrp)
    (P₀ M₀ : GroupScheme (Spec (CommRingCat.of F))) (p₀ : P₀ ⟶ G)
    (m₀ : M₀ ⟶ P₀) (t₀ : T.toGrp ⟶ M₀),
    IsParabolicSubgroup p₀ ∧ IsRationalLeviSubgroup m₀ ∧ IsMaximalTorus t₀ ∧
    PresentsTorusLevi ν i p₀ m₀ t₀ ∧
    PresentsTorusLevi (Dynamic.baseChangeCocharacter (algebraBaseMap F V) ν) X.k r n s ∧
    ¬ IsIso (m₀ ≫ p₀) ∧
    (∀ χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ T.toGrp, IsCentral (χ ≫ t₀)) ∧
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K) (_ : IsGalois F K)
    (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : Algebra K L)
    (_ : Algebra E L) (_ : IsScalarTower F K L) (_ : IsScalarTower F E L) (_ : IsGalois K L),
    let D := GroupScheme.baseChange (baseMap F K)
    let C := GroupScheme.baseChange (baseMap K (AlgebraicClosure K))
    let TK := atField F K T
    let W := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K
    IntermediateField.adjoin K (Set.range (algebraMap E L)) = ⊤ ∧
    Module.finrank K L = Module.finrank F E ∧ IsSplitTorus (atField K L TK).toGrp ∧
    IsQuasiSplit (D.obj G) ∧
    ∃ (U : Finset (HeightOneSpectrum (𝓞 K))) (hq : IsAdjointQuotient (D.map q))
      (a : TwistedConjugacy.Cocycle Gal(AlgebraicClosure K/K) (GeometricPoints (D.obj A)))
      (H : GroupScheme (Spec (CommRingCat.of K))) (e : C.obj H ≅ C.obj (D.obj G)) (j : TK.toGrp ⟶ H),
      U.card = 3 * Module.finrank F E ∧ 3 ≤ U.card ∧
      (∃ R : FullCompletion K L, R.v ∉ U ∧ P.IsCopy R) ∧
      IsLocallyConstant a.val ∧ IsConnectedReductive H ∧
      IsAdjointTwist K (AlgebraicClosure K) hq a H e ∧
      IsMaximalTorus j ∧ C.map j ≫ e.hom = C.map (D.map i) ∧
      HasSplitMaximalTorus (baseChanged K L H) ∧
      (X.b.val = 1 → H = D.obj G ∧ IsQuasiSplit H) ∧
      (∀ v ∉ U, IsQuasiSplit (baseChanged K (W v) H)) ∧
      (∀ w : NumberField.InfinitePlace K, IsQuasiSplit (baseChanged K w.Completion H)) ∧
      ∃ (P₁ M : GroupScheme (Spec (CommRingCat.of K))) (p : P₁ ⟶ H) (m : M ⟶ P₁) (t : TK.toGrp ⟶ M),
        IsParabolicSubgroup p ∧ IsRationalLeviSubgroup m ∧ IsMaximalTorus t ∧
        HasSplitMaximalTorus (baseChanged K L M) ∧
        PresentsTorusLevi (Dynamic.baseChangeCocharacter (algebraBaseMap F K) ν) j p m t ∧
        MatchesInnerLevi K TK (D.map q) a (D.map p₀) (D.map m₀) (D.map t₀) p m t e ∧
        ¬ IsIso (m ≫ p) ∧
        (∀ χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ TK.toGrp, IsCentral (χ ≫ t)) ∧
        ∀ v ∈ U, (∃ R : FullCompletion K L, R.v = v ∧ P.IsCopy R) ∧
          ∃ _ : v.asIdeal.LiesOver P.v.asIdeal,
            MatchesMarkedLeviCopy F (P.v.adicCompletion F) K (v.adicCompletion K) q i X j p m t r n s
              (completionChart (PlaceEmbeddings.standard K) (.inr v) e)

/-- Start with a local torus in the quasisplit reference group. Choose a global
torus model uniformly in the local twist and pair. Identify the two charts before
globalizing the actual base changes of the local parabolic and Levi. -/
def MarkedLeviModelStatement : Prop :=
  ∀ (F E : Type) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] (P : FullCompletion F E)
    (G A : GroupScheme (Spec (CommRingCat.of F))) (q : G ⟶ A), IsAdjointQuotient q → IsQuasiSplit G →
    letI : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2
    let V := P.v.adicCompletion F
    let B := GroupScheme.baseChange (baseMap F V)
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of V))) (j : T.toGrp ⟶ B.obj G),
      IsMaximalTorus j → IsSplitTorus (baseChanged V (P.w.1.adicCompletion E) T.toGrp) →
      ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G)
        (a : B.obj S.toGrp ≅ T.toGrp) (g : Over.mk (𝟙 _) ⟶ (B.obj G).X),
        IsMaximalTorus i ∧ B.map i ≫ ((B.obj G).innerIso g).hom = a.hom ≫ j ∧
        ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K)
          (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : Algebra K L)
          (_ : Algebra E L) (_ : IsScalarTower F K L) (_ : IsScalarTower F E L) (_ : IsGalois K L),
          let D := GroupScheme.baseChange (baseMap F K)
          let SK := atField F K S
          IntermediateField.adjoin K (Set.range (algebraMap E L)) = ⊤ ∧
          Module.finrank K L = Module.finrank F E ∧
          IsAdjointQuotient (D.map q) ∧ IsQuasiSplit (D.obj G) ∧
          IsMaximalTorus (T := SK) (D.map i) ∧ IsSplitTorus (atField K L SK).toGrp ∧
          ∃ Q : FullCompletion K L, P.IsCopy Q ∧ ∃ _ : Q.v.asIdeal.LiesOver P.v.asIdeal,
            let W := Q.v.adicCompletion K
            let C := GroupScheme.baseChange (baseMap K W)
            ∀ X : MarkedLocalTwist V (B.map q) j, IsConnectedReductive X.J →
              let R := GroupScheme.baseChange (baseMap V W)
              let Z := GroupScheme.baseChange (baseMap W (AlgebraicClosure W))
              let d := (copiedGroupIso F V K W S.toGrp).symm ≪≫ R.mapIso a
              let u := (R.mapIso ((B.obj G).innerIso g)).symm ≪≫ copiedGroupIso F V K W G
              ∃ (Y : MarkedLocalTwist W (T := atField K W SK) (C.map (D.map q)) (C.map (D.map i)))
                (emb : AlgebraicClosure V →ₐ[V] AlgebraicClosure W) (f : R.obj X.J ≅ Y.J),
                IsConnectedReductive Y.J ∧ d.hom ≫ R.map X.k ≫ f.hom = Y.k ∧
                Z.map f.hom ≫ Y.l.hom = (extendTwistChart emb X.l).hom ≫ Z.map u.hom ∧
                (X.b.val = 1 → Y.b.val = 1) ∧
                ∀ (P₁ M : GroupScheme (Spec (CommRingCat.of V))) (p : P₁ ⟶ X.J) (m : M ⟶ P₁)
                  (t : T.toGrp ⟶ M), IsParabolicSubgroup p → IsRationalLeviSubgroup m →
                  t ≫ m ≫ p = X.k → ¬ IsIso (m ≫ p) →
                  (∀ χ : (Gm (Spec (CommRingCat.of V))).toGrp ⟶ T.toGrp, IsCentral (χ ≫ t)) →
                  GlobalizesMarkedLevi K L Q (D.map q) (T := SK) (D.map i) Y
                    (R.map p ≫ f.hom) (R.map m) (d.hom ≫ R.map t)

end Langlands.Stabilization.Ordinary.Local
