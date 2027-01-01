import Langlands.Geometry.Perverse.EtaleUnit
import Langlands.Geometry.Perverse.HeartDetection

/-! # Finite étale descent of the affine test condition -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale.CondensedRing Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {ι : PadicAlgCl ℓ →+* ℂ} {w : ℝ}

local instance testLocallyOfFiniteType (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] :
    LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
local instance testQuasiCompact (X : Over (Spec (.of k))) [QuasiCompact X.hom] :
    QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
local instance testIsSeparated (X : Over (Spec (.of k))) [IsSeparated X.hom] :
    IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›

/-- A mixed perverse complex satisfying the weight bound on affine tests. -/
def Tested (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ) (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] :
    ObjectProperty (Db ℓ X.left) :=
  fun A ↦ heart ℓ X.left A ∧ ArithmeticMixed ι X A ∧
    OnTests ((weilRealization k ℓ X).obj A) 0 (fun F ↦ F.IsMixedOfWeightsAtMost ι w)

variable {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

lemma Tested.of_iso {A B : Db ℓ X.left} (e : A ≅ B) (h : Tested ι w X A) :
    Tested ι w X B := by
  refine ⟨⟨(le ℓ X.left 0).prop_of_iso e h.1.1, (ge ℓ X.left 0).prop_of_iso e h.1.2⟩,
    (ArithmeticMixed ι X).prop_of_iso e h.2.1, ?_⟩
  intro U _ _ _ _ _ j _ _
  let F := weilRealization k ℓ X ⋙ WeilComplex.upperStar j ⋙
    WeilComplex.derivedLowerShriek k ℓ (U ↘ Spec (.of k)) ⋙ WeilComplex.homologySheaf 0
  exact (h.2.2 U j).of_iso (F.mapIso e)

lemma Tested.pullback (p : Y ⟶ X) [Etale p.left] [QuasiCompact p.left] [IsSeparated p.left]
    {A : Db ℓ X.left} (h : Tested ι w X A) :
    Tested ι w Y ((pull ℓ p.left).obj A) := by
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  refine ⟨heart_pull_etale ℓ p ⟨A, h.1⟩, h.2.1.pull p, ?_⟩
  intro U _ _ _ _ _ j _ _
  let F := WeilComplex.upperStar (k₀ := k) (l := ℓ) j ⋙
    WeilComplex.derivedLowerShriek k ℓ (U ↘ Spec (.of k)) ⋙ WeilComplex.homologySheaf 0
  exact (onTestsPull p.left h.2.2 U j).of_iso
    (F.mapIso ((weilRealizationUpperStarIso ℓ p).app A).symm)

lemma Tested.of_mono {A B : Heart ℓ X.left} (f : A ⟶ B) [Mono f]
    (h : Tested ι w X B.obj) : Tested ι w X A.obj := by
  let := abelianMiddle k (.inl inferInstance) ℓ Fact.out X.left X.hom
  have hc := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0
  have he : (ShortComplex.cokernelSequence f).ShortExact :=
    .mk' (ShortComplex.cokernelSequence_exact _) (inferInstanceAs (Mono f)) inferInstance
  obtain ⟨δ, hδ⟩ := (heart_shortExact_iff ℓ hc _).mp he
  obtain ⟨c, ht⟩ := weilRealization_triangulated ℓ X
  exact ⟨A.property, h.2.1.of_mono f,
    onTests_first ι _ ((weilRealization k ℓ X).map_distinguished _ hδ)
      (testVanishing ℓ X (cokernel f)).1 h.2.2⟩

set_option maxHeartbeats 900000 in
lemma heartOfCover (p : Y ⟶ X) [IsFinite p.left] [Etale p.left] [Surjective p.left]
    {A : Db ℓ X.left} (h : heart ℓ Y.left ((pull ℓ p.left).obj A)) : heart ℓ X.left A := by
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  refine ⟨(le_pull_integral_iff ℓ p.left A 0).mpr h.1, ?_⟩
  apply (middleDuality k ℓ X 0 A).2.2.mpr
  apply (le_pull_integral_iff ℓ p.left _ _).mpr
  let e := etalePurity ℓ p (verdierDual ℓ (X := X) A) ≪≫ shriekDualIso ℓ p A
  exact (le ℓ Y.left (-0)).prop_of_iso e.symm ((middleDuality k ℓ Y 0 _).2.2.mp h.2)

set_option maxHeartbeats 1200000 in
/-- Mixedness, perversity and the affine test bound descend together. -/
lemma Tested.of_cover (p : Y ⟶ X) [IsFinite p.left] [Etale p.left] [Surjective p.left]
    {A : Db ℓ X.left} (h : Tested ι w Y ((pull ℓ p.left).obj A)) :
    Tested ι w X A := by
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  have r : PushStable ℓ p.left := boundedConstructible_rightDerivedLowerStar_obj ℓ p
  let M : Heart ℓ X.left := ⟨A, heartOfCover p h.1⟩
  obtain ⟨B, i, hi, e⟩ := etaleUnit p r M
  apply Tested.of_mono i
  refine ⟨B.property, ?_, ?_⟩
  · rw [e]
    exact h.2.1.push p r
  · rw [e]
    let L := (pull ℓ p.left).obj A
    let a := (realizationPushIso p r).app L
    let b := WeilComplex.derivedLowerShriekObjIsoDerivedLowerStar p.left
      ((weilRealization k ℓ Y).obj L)
    intro U _ _ _ _ _ j _ _
    let F := WeilComplex.upperStar (k₀ := k) (l := ℓ) j ⋙
      WeilComplex.derivedLowerShriek k ℓ (U ↘ Spec (.of k)) ⋙ WeilComplex.homologySheaf 0
    exact (onTestsAffineShriek p.left h.2.2 U j).of_iso (F.mapIso (b ≪≫ a.symm))

set_option maxHeartbeats 800000 in
lemma Tested.shriek [Fact (ringChar k).Prime] (f : Y ⟶ X) [IsAffineHom f.left]
    [LocallyOfFiniteType f.left] {A : Db ℓ Y.left} (h : Tested ι w Y A)
    (hle : le ℓ X.left 0 ((boundedConstructibleLowerShriek ℓ f).obj A))
    (hd : DetectsHeart ι X) :
    ((WeilComplex.derivedLowerShriek k ℓ f.left).obj
      ((weilRealization k ℓ Y).obj A)).IsMixedOfWeightsAtMost ι w :=
  affineShriekBound f ⟨A, h.1⟩ hle hd h.2.1 h.2.2

end Langlands.Geometry.Perverse.WeightAmplification
