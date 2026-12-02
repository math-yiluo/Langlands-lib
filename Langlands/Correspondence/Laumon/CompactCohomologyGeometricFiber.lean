import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FourierRealization
import WeilConjectures.WeilSheaf.SmoothPurityUnitBaseChangeGeometricFiber

/-!
# Condensed compactly supported direct image on the geometric fibre

The base change comparison for a weakly étale pullback of a compactification
restricts to bounded constructible complexes. In particular, pulling the
compactly supported direct image on `Spec k` back to `Spec k̄` gives the
compactly supported direct image on the geometric fibre.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable (ℓ : ℕ) [Fact ℓ.Prime]

set_option maxHeartbeats 3000000 in
private def schemeUpperStarCompInclusionIso {X Y : Scheme.{u}} (p : Y ⟶ X) :
    schemeUpperStar ℓ p ⋙ (boundedConstructible _).ι ≅
      (boundedConstructible _).ι ⋙
        (CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) p).mapDerivedCategory :=
  ObjectProperty.liftCompιIso _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (leftDerivedUpperStarIsoMapDerivedCategory
      (Profinite.padicAlgClRingObj ℓ) p)

section WeaklyEtale

variable {k k' : Type u} [Field k] [Field k']
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar k').Prime] [Fact (ringChar k' ≠ ℓ)]
  {X Y : Over (Spec (.of k))} {X' Y' : Over (Spec (.of k'))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
  [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]

set_option maxHeartbeats 5000000 in
/-- The weakly étale compactification base change isomorphism on bounded constructible
complexes. The two pairs of schemes may be over different fields. -/
def compactSupportWeaklyEtaleBaseChangeIso
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (c : Compactification f.left) (c' : Compactification f'.left)
    {pX : X'.left ⟶ X.left} {pZ : c'.Z ⟶ c.Z} {pY : Y'.left ⟶ Y.left}
    (hi : IsPullback c'.i pX pZ c.i) (hg : IsPullback pZ c'.g c.g pY)
    [hZ : WeaklyEtale pZ] [hY : WeaklyEtale pY] :
    boundedConstructibleLowerShriekOfCompactification ℓ c ⋙ schemeUpperStar ℓ pY ≅
      schemeUpperStar ℓ pX ⋙ boundedConstructibleLowerShriekOfCompactification ℓ c' := by
  let Λ := Profinite.padicAlgClRingObj.{u} ℓ
  let P := boundedConstructible (condensedRingObj Λ Y'.left)
  let P_Y := (CondensedRing.upperStar Λ pY).mapDerivedCategory
  let e := rightDerivedLowerShriekOfCompactificationBaseChangeIso Λ c c' hi hg
  apply ((ObjectProperty.fullyFaithfulι P).whiskeringRight _).preimageIso
  exact Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (schemeUpperStarCompInclusionIso ℓ pY) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (boundedConstructibleLowerShriekOfCompactificationCompatibility ℓ c)
      P_Y ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ e ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (schemeUpperStarCompInclusionIso ℓ pX).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (boundedConstructibleLowerShriekOfCompactificationCompatibility ℓ c').symm ≪≫
    (Functor.associator _ _ _).symm

end WeaklyEtale

/-- The structure morphism of a scheme over a field, viewed in the over category. -/
abbrev toFourierBase {k : Type u} [Field k] (X : Over (Spec (.of k))) : X ⟶ fourierBase k :=
  Over.homMk X.hom (Category.comp_id _)

set_option maxHeartbeats 5000000 in
/-- The condensed lower shriek for the structure morphism of the geometric fibre. -/
abbrev geometricFiberLowerShriek
    {k : Type u} [Field k] [Finite k]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] :=
  boundedConstructibleLowerShriek (k := AlgebraicClosure k) (X := geometricFiberOver X)
    (Y := fourierBase (AlgebraicClosure k)) ℓ (toFourierBase (geometricFiberOver X))

private theorem weaklyEtale_algebraicClosurePullback
    {k : Type u} [Field k] [Finite k] {Z : Scheme.{u}} (p : Z ⟶ Spec (.of k)) :
    WeaklyEtale (pullback.fst p (AlgebraicGeometry.specAlgebraicClosure k)) :=
  p.weaklyEtale_geometricFiberProj

set_option maxHeartbeats 5000000 in
private def compactSupportGeometricFiberOfCompactificationsIso
    {k : Type u} [Field k] [Finite k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (c : Compactification X.hom) (d : Compactification X.hom.geometricFiberToAlgebraicClosure) :
    letI : Fact (ringChar (AlgebraicClosure k)).Prime :=
      ⟨Algebra.ringChar_eq k (AlgebraicClosure k) ▸ Fact.out⟩
    letI : Fact (ringChar (AlgebraicClosure k) ≠ ℓ) :=
      ⟨Algebra.ringChar_eq k (AlgebraicClosure k) ▸ Fact.out⟩
    boundedConstructibleLowerShriekOfCompactification ℓ (f := toFourierBase X) c ⋙
        schemeUpperStar ℓ (AlgebraicGeometry.specAlgebraicClosure k) ≅
      schemeUpperStar ℓ X.hom.geometricFiberProj ⋙
        boundedConstructibleLowerShriekOfCompactification (k := AlgebraicClosure k) ℓ
          (X := geometricFiberOver X) (Y := fourierBase (AlgebraicClosure k))
          (f := toFourierBase (geometricFiberOver X)) d := by
  let s : (fourierBase (AlgebraicClosure k)).left ⟶ (fourierBase k).left :=
    AlgebraicGeometry.specAlgebraicClosure k
  let sq : IsPullback X.hom.geometricFiberProj X.hom.geometricFiberToAlgebraicClosure X.hom s :=
    IsPullback.of_hasPullback _ _
  let c' := c.ofIsPullback sq
  let pZ : c'.Z ⟶ c.Z := pullback.fst c.g s
  have : Algebra.IndEtale k (AlgebraicClosure k) :=
    Algebra.IndEtale.of_isSeparable k (AlgebraicClosure k)
  have hY : WeaklyEtale s := inferInstanceAs
    (WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))))
  have hZ : WeaklyEtale pZ := weaklyEtale_algebraicClosurePullback (k := k) c.g
  let hi : IsPullback c'.i X.hom.geometricFiberProj pZ c.i :=
    (c.isPullback_i_ofIsPullback sq).flip
  let hg : IsPullback pZ c'.g c.g s := IsPullback.of_hasPullback c.g s
  let e := compactSupportWeaklyEtaleBaseChangeIso ℓ
    (f := toFourierBase X) (f' := toFourierBase (geometricFiberOver X))
    c c' (pX := X.hom.geometricFiberProj) (pZ := pZ) (pY := s) hi hg (hZ := hZ) (hY := hY)
  let a' := toFourierBase (geometricFiberOver X)
  let e' := boundedConstructibleLowerShriekOfCompactificationIso_padicAlgCl (k := AlgebraicClosure k)
    ℓ (X := geometricFiberOver X) (Y := fourierBase (AlgebraicClosure k)) (f := a') c' d
  exact e ≪≫ Functor.isoWhiskerLeft (schemeUpperStar ℓ X.hom.geometricFiberProj) e'

set_option maxHeartbeats 5000000 in
/-- Pulling the compactly supported direct image on `Spec k` back to `Spec k̄`
gives the compactly supported direct image of the pullback to the geometric fibre. -/
def compactSupportGeometricFiberIso
    {k : Type u} [Field k] [Finite k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] :
    letI : Fact (ringChar (AlgebraicClosure k)).Prime :=
      ⟨Algebra.ringChar_eq k (AlgebraicClosure k) ▸ Fact.out⟩
    letI : Fact (ringChar (AlgebraicClosure k) ≠ ℓ) :=
      ⟨Algebra.ringChar_eq k (AlgebraicClosure k) ▸ Fact.out⟩
    boundedConstructibleLowerShriek ℓ (toFourierBase X) ⋙
        schemeUpperStar ℓ (AlgebraicGeometry.specAlgebraicClosure k) ≅
      schemeUpperStar ℓ X.hom.geometricFiberProj ⋙ geometricFiberLowerShriek ℓ X :=
  compactSupportGeometricFiberOfCompactificationsIso ℓ X (compactificationOverField (toFourierBase X))
    (compactificationOverField (toFourierBase (geometricFiberOver X)))

end Langlands.Henniart.Laumon
