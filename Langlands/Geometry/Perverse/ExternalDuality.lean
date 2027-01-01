import Langlands.Geometry.Perverse.ExternalHeart
import Langlands.Geometry.Perverse.ExternalUpper
import Langlands.Geometry.Perverse.MiddleDualityProof
import WeilConjectures.TraceFormula.KunnethVerdierTheorem
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

/-! # External products and Verdier duality for the middle heart -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale.CondensedRing MonoidalClosed
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived
attribute [local instance] boundedConstructibleBraiding

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)]

section

variable {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

set_option maxHeartbeats 1200000 in
private def projectionIso (f : Y ⟶ X) (A : Db ℓ X.left) :
    boundedConstructibleLowerShriek ℓ f ⋙ tensorRight A ≅
      tensorRight ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f).obj A) ⋙
        boundedConstructibleLowerShriek ℓ f :=
  NatIso.ofComponents (fun B ↦ asIso (boundedConstructibleExceptionalProjectionMorphism ℓ f B A))
    (fun g ↦ boundedConstructibleExceptionalProjectionMorphism_natural_left ℓ f g A)

private abbrev dbClosed (Z : Over (Spec (.of k))) [LocallyOfFiniteType Z.hom]
    [QuasiCompact Z.hom] [IsSeparated Z.hom] (A : Db ℓ Z.left) : Closed A :=
  ⟨_, boundedConstructibleTensorIhomAdjunction (X := Z) A⟩

set_option maxHeartbeats 1200000 in
/-- The extraordinary inverse image of a Verdier dual is the dual of the inverse image. -/
def shriekDualIso (f : Y ⟶ X) (A : Db ℓ X.left) :
    (boundedConstructibleUpperShriek ℓ f).obj (verdierDual ℓ (X := X) A) ≅
      verdierDual ℓ (X := Y)
        ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f).obj A) := by
  let B := (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f).obj A
  let cA := dbClosed ℓ X A
  let cB := dbClosed ℓ Y B
  let a := (ihom.adjunction A).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight A)
  let b := (ihom.adjunction B).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight B)
  let c := boundedConstructibleUpperShriekAdjunction ℓ f
  let e := Adjunction.rightAdjointUniq ((c.comp a).ofNatIsoLeft (projectionIso ℓ f A)) (b.comp c)
  exact e.app (dualizingComplex ℓ X) ≪≫ (ihom B).mapIso (upperShriekDualizingComplexIso ℓ f)

set_option maxHeartbeats 1200000 in
def externalDualIso (A B : Db ℓ X.left) :
    externalProduct ℓ (X := X) (Y := X) (verdierDual ℓ (X := X) A) (verdierDual ℓ (X := X) B) ≅
      verdierDual ℓ (X := X ⨯ X) (externalProduct ℓ (X := X) (Y := X) A B) := by
  let P := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
    (prod.fst : X ⨯ X ⟶ X)
  let Q := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
    (prod.snd : X ⨯ X ⟶ X)
  let cA := dbClosed ℓ (X ⨯ X) (P.obj A)
  let cB := dbClosed ℓ (X ⨯ X) (Q.obj B)
  let cAB := dbClosed ℓ (X ⨯ X) (P.obj A ⊗ Q.obj B)
  exact asIso (kunnethVerdierMap ℓ (X := X) (Y := X) (verdierDual ℓ (X := X) A) B) ≪≫
    (ihom (Q.obj B)).mapIso (shriekDualIso ℓ (prod.fst : X ⨯ X ⟶ X) A) ≪≫
    (ihomCurryIso (P.obj A) (Q.obj B) (dualizingComplex ℓ (X ⨯ X))).symm

end

omit [Fact (ringChar k).Prime] in
theorem externalHeart [Fintype k] : ExternalHeart k ℓ := by
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  intro X _ _ _ A B
  refine ⟨externalUpper ℓ X A.obj B.obj A.property.1 B.property.1, ?_⟩
  apply (middleDuality k ℓ (X ⨯ X) 0 _).2.2.mpr
  rw [neg_zero]
  apply (le ℓ (X ⨯ X).left 0).prop_of_iso (externalDualIso ℓ (X := X) A.obj B.obj)
  apply externalUpper ℓ X
  · simpa only [neg_zero] using (middleDuality k ℓ X 0 A.obj).2.2.mp A.property.2
  · simpa only [neg_zero] using (middleDuality k ℓ X 0 B.obj).2.2.mp B.property.2

end Langlands.Geometry.Perverse.WeightAmplification
