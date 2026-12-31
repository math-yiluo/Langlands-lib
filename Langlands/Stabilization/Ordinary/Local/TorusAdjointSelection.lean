import Langlands.Stabilization.Ordinary.Local.TorusAdjointAtPlace
import Langlands.Stabilization.Ordinary.Local.TorusAdjointTransfer

/-! # Realizing prescribed local twists with marked maximal tori on a subset of places -/

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Langlands.GroupScheme Langlands.GroupScheme.NumberFieldHasseKernel
open Langlands.GroupScheme.GaloisPointComparison Langlands.Galois Langlands.Endoscopy
open Langlands.Stabilization.Elliptic
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Local

/-- A local inner form with a chart that respects a prescribed maximal torus. -/
structure MarkedLocalTwist (L : Type) [Field L] [CharZero L]
    {G A : GroupScheme (Spec (CommRingCat.of L))}
    {T : CommGroupScheme (Spec (CommRingCat.of L))} (q : G ⟶ A) (i : T.toGrp ⟶ G) where
  quotient : IsAdjointQuotient q
  J : GroupScheme (Spec (CommRingCat.of L))
  k : T.toGrp ⟶ J
  maximal : IsMaximalTorus k
  b : TwistedConjugacy.Cocycle Gal(AlgebraicClosure L/L) (GeometricPoints A)
  locallyConstant : IsLocallyConstant b.val
  l : baseChanged L (AlgebraicClosure L) J ≅ baseChanged L (AlgebraicClosure L) G
  twist : IsAdjointTwist L (AlgebraicClosure L) quotient b J l
  marked : (GroupScheme.baseChange (baseMap L (AlgebraicClosure L))).map k ≫ l.hom =
    (GroupScheme.baseChange (baseMap L (AlgebraicClosure L))).map i

/-- Arbitrary prescribed twists at sufficiently many full places can be realized
simultaneously on a proper subset, including their marked torus and inner comparisons. -/
def TorusAdjointSelectionStatement : Prop :=
  ∀ (F E : Type) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E]
    (G A : GroupScheme (Spec (CommRingCat.of F))) (q : G ⟶ A) (hq : IsAdjointQuotient q)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G), IsMaximalTorus i →
    let TE := (CommGroupScheme.baseChange (algebraBaseMap F E)).obj T
    let d := Module.finrank F E
    let r := Module.finrank ℤ (cocharacterLattice TE)
    IsSplitTorus TE.toGrp →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))),
      (∀ v ∈ S, ∃ P : FullCompletion F E, P.v = v) → d ^ r * (3 * d) < S.card →
      let L := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F
      let V := fun v => GroupScheme.baseChange (baseMap F (L v))
      let B := GroupScheme.baseChange (baseMap F (AlgebraicClosure F))
      ∀ X : ∀ v ∈ S, MarkedLocalTwist (L v) (T := LocalTorusComparison.atField F (L v) T)
        ((V v).map q) ((V v).map i),
      ∃ (U : Finset (HeightOneSpectrum (𝓞 F)))
        (a : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (GeometricPoints A))
        (H : GroupScheme (Spec (CommRingCat.of F))) (e : B.obj H ≅ B.obj G) (j : T.toGrp ⟶ H),
        U ⊂ S ∧ U.card = 3 * d ∧ 3 ≤ U.card ∧
        IsLocallyConstant a.val ∧ IsConnectedReductive H ∧
        IsAdjointTwist F (AlgebraicClosure F) hq a H e ∧
        IsMaximalTorus j ∧ B.map j ≫ e.hom = B.map i ∧
        ((∀ v h, (X v h).b.val = 1) → H = G) ∧
        (∀ v ∉ U, TrivialTwistAt F (L v) ((PlaceEmbeddings.standard F).finite v) G H A a) ∧
        (∀ w : NumberField.InfinitePlace F, TrivialTwistAt F w.Completion
          ((PlaceEmbeddings.standard F).infinite w) G H A a) ∧
        ∀ v (h : v ∈ S), v ∈ U →
          let R := CommAlgCat.of (L v) (AlgebraicClosure (L v))
          let ev := completionChart (PlaceEmbeddings.standard F) (.inr v) e
          ∃ (f : (V v).obj H ≅ (X v h).J) (z : ((V v).obj A).affinePoints R),
            (V v).map j ≫ f.hom = (X v h).k ∧
            ∀ y : ((V v).obj H).affinePoints R,
              twistChart (L v) _ (X v h).l (((V v).obj H).affinePointsTarget f.hom R y) =
                (X v h).quotient.innerAction.act z (twistChart (L v) _ ev y)

end Langlands.Stabilization.Ordinary.Local
