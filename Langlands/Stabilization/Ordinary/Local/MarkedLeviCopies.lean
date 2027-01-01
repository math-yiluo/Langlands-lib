import Langlands.Stabilization.Ordinary.Local.MarkedLeviCopy
import Langlands.Stabilization.Ordinary.Local.TorusLeviGlobalization

/-! # Simultaneous globalization of a marked local Levi pair -/

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Langlands.GroupScheme Langlands.GroupScheme.NumberFieldHasseKernel
open Langlands.GroupScheme.GaloisPointComparison Langlands.Galois Langlands.Endoscopy
open Langlands.Stabilization.Elliptic Langlands.Global
open scoped CategoryTheory.MonObj NumberField.LiesOver
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LocalTorusComparison

/-- The geometric chart identifies the chains uniquely. On the Levi its
Galois discrepancy is conjugation by a point of the reference torus mapping
to the value of the ambient twisting cocycle. -/
def MatchesInnerLevi (K : Type) [Field K] [CharZero K]
    {G A P M H Q N : GroupScheme (Spec (CommRingCat.of K))}
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (q : G ⟶ A)
    (a : TwistedConjugacy.Cocycle Gal(AlgebraicClosure K/K) (GeometricPoints A))
    (p : P ⟶ G) (m : M ⟶ P) (t : T.toGrp ⟶ M) (r : Q ⟶ H) (n : N ⟶ Q) (s : T.toGrp ⟶ N)
    (e : baseChanged K (AlgebraicClosure K) H ≅ baseChanged K (AlgebraicClosure K) G) : Prop :=
  let C := GroupScheme.baseChange (baseMap K (AlgebraicClosure K))
  let R := CommAlgCat.of K (AlgebraicClosure K)
  let u := affinePointsTarget T.toGrp t R
  let v := affinePointsTarget T.toGrp (t ≫ (m ≫ p) ≫ q) R
  let matchPair := MatchesTorusLevi (T := atField K (AlgebraicClosure K) T)
    (C.map r) (C.map n) (C.map s) (C.map p) (C.map m) (C.map t) e
  ∃ w, matchPair w ∧ (∀ w', matchPair w' → w' = w) ∧
    ∀ σ : Gal(AlgebraicClosure K/K), ∃ x, v x = a.val σ ∧ ∀ y : N.affinePoints R,
      twistChart K _ w.2 (σ • y) = u x * (σ • twistChart K _ w.2 y) * (u x)⁻¹

/-- Lift a local marked pair at a full place to a reference pair and a
global inner pair with prescribed copies and the same properness and
ellipticity tests. -/
def MarkedLeviCopiesStatement : Prop :=
  ∀ (F E : Type) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] (P : FullCompletion F E)
    (G A : GroupScheme (Spec (CommRingCat.of F))) (q : G ⟶ A), IsAdjointQuotient q →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G), IsMaximalTorus i →
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp →
    let V := P.v.adicCompletion F
    let B := GroupScheme.baseChange (baseMap F V)
    ∀ X : MarkedLocalTwist V (T := LocalTorusComparison.atField F V T) (B.map q) (B.map i),
    IsConnectedReductive X.J →
    let TV := atField F V T
    ∀ (Q N : GroupScheme (Spec (CommRingCat.of V))) (r : Q ⟶ X.J) (n : N ⟶ Q) (s : TV.toGrp ⟶ N),
    IsParabolicSubgroup r → IsRationalLeviSubgroup n → s ≫ n ≫ r = X.k →
    ∃ (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ T.toGrp)
      (P₀ M₀ : GroupScheme (Spec (CommRingCat.of F))) (p₀ : P₀ ⟶ G)
      (m₀ : M₀ ⟶ P₀) (t₀ : T.toGrp ⟶ M₀),
      IsParabolicSubgroup p₀ ∧ IsRationalLeviSubgroup m₀ ∧ IsMaximalTorus t₀ ∧
      PresentsTorusLevi ν i p₀ m₀ t₀ ∧
      PresentsTorusLevi (Dynamic.baseChangeCocharacter (algebraBaseMap F V) ν) X.k r n s ∧
      (¬ IsIso (m₀ ≫ p₀) ↔ ¬ IsIso (n ≫ r)) ∧
      ((∀ χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ T.toGrp, IsCentral (χ ≫ t₀)) ↔
        ∀ ψ : (Gm (Spec (CommRingCat.of V))).toGrp ⟶ TV.toGrp, IsCentral (ψ ≫ s)) ∧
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
        ∃ (P₁ M : GroupScheme (Spec (CommRingCat.of K))) (p : P₁ ⟶ H) (m : M ⟶ P₁) (t : TK.toGrp ⟶ M),
          IsParabolicSubgroup p ∧ IsRationalLeviSubgroup m ∧ IsMaximalTorus t ∧
          PresentsTorusLevi (Dynamic.baseChangeCocharacter (algebraBaseMap F K) ν) j p m t ∧
          MatchesInnerLevi K TK (D.map q) a (D.map p₀) (D.map m₀) (D.map t₀) p m t e ∧
          (¬ IsIso (m ≫ p) ↔ ¬ IsIso (n ≫ r)) ∧
          ((∀ χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ TK.toGrp, IsCentral (χ ≫ t)) ↔
            ∀ ψ : (Gm (Spec (CommRingCat.of V))).toGrp ⟶ TV.toGrp, IsCentral (ψ ≫ s)) ∧
          ∀ (v : HeightOneSpectrum (𝓞 K)), v ∈ U → ∃ _ : v.asIdeal.LiesOver P.v.asIdeal,
            MatchesMarkedLeviCopy F (P.v.adicCompletion F) K (v.adicCompletion K) q i X j p m t r n s
              (completionChart (PlaceEmbeddings.standard K) (.inr v) e)

end Langlands.Stabilization.Ordinary.Local
