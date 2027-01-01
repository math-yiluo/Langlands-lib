import Langlands.Geometry.Perverse.WeightTestsAndSquare
import Langlands.Geometry.Perverse.WeightSquareReflection
import Langlands.Geometry.Perverse.DescentTensor
import Langlands.Geometry.Perverse.MixedDualProof
import Langlands.Correspondence.Laumon.WeilRealizationOperations
import WeilConjectures.WeilSheaf.UpperStarId

/-! # Weight bounds on the external square -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CategoryTheory.Limits
open Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 30000] adicDerived

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
open AlgebraicGeometry.WeilComplex

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    [QuasiCompact (Y ↘ Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]
    {ι : PadicAlgCl ℓ →+* ℂ}

private def sectionIso (f : Y ⟶ X) (d : X ⟶ Y) [f.IsOver (Spec (.of k))]
    [d.IsOver (Spec (.of k))] (h : d ≫ f = 𝟙 X) (K : WeilComplex k ℓ X) :
    (upperStar d).obj ((upperStar f).obj K) ≅ K :=
  ((upperStarCompIso d f).symm ≪≫ upperStarCongrIso h ≪≫ upperStarIdIso X).app K

private lemma squareViaSection (f g : Y ⟶ X) (d : X ⟶ Y) [f.IsOver (Spec (.of k))]
    [g.IsOver (Spec (.of k))] [d.IsOver (Spec (.of k))] (hf : d ≫ f = 𝟙 X) (hg : d ≫ g = 𝟙 X)
    (K : WeilComplex k ℓ X) (hm : WeilMixed ι K) (N : WeilComplex k ℓ Y)
    (e : N ≅ weilTensor ((upperStar f).obj K) ((upperStar g).obj K)) (v : ℝ) :
    N.IsMixedOfWeightsAtMost ι (2 * v) ↔ K.IsMixedOfWeightsAtMost ι v := by
  constructor
  · intro hN
    obtain ⟨w, hw⟩ := hm
    apply reflectSquare hw
    have hd := (finiteWeightDetection k ℓ ι _ _ d).1 _ _ (hN.of_iso e)
    exact hd.of_iso ((pullWeilTensor d _ _).some ≪≫
      (nativeConstructibleTensor k ℓ X).mapIso
        ((sectionIso f d hf K).prod (sectionIso g d hg K)))
  · intro hK
    rw [two_mul]
    exact (mixed_tensor ((finiteWeightDetection k ℓ ι _ _ f).1 _ _ hK)
      ((finiteWeightDetection k ℓ ι _ _ g).1 _ _ hK)).of_iso e.symm

end

open AlgebraicGeometry.ProEtale.CondensedRing

section
variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    {ι : PadicAlgCl ℓ →+* ℂ}

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

set_option maxHeartbeats 600000 in
private def realizationPair (f g : Y ⟶ X) (K : Db ℓ X.left) :
    letI : LocallyOfFiniteType (Y.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType Y.hom›
    letI : QuasiCompact (Y.left ↘ Spec (.of k)) := ‹QuasiCompact Y.hom›
    letI : IsSeparated (Y.left ↘ Spec (.of k)) := ‹IsSeparated Y.hom›
    let M := (weilRealization k ℓ X).obj K
    (weilRealization k ℓ Y).obj ((boundedConstructibleUpperStar Λ ℓ f).obj K ⊗
      (boundedConstructibleUpperStar Λ ℓ g).obj K) ≅
      weilTensor ((WeilComplex.upperStar f.left).obj M) ((WeilComplex.upperStar g.left).obj M) := by
  letI : LocallyOfFiniteType (Y.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType Y.hom›
  letI : QuasiCompact (Y.left ↘ Spec (.of k)) := ‹QuasiCompact Y.hom›
  letI : IsSeparated (Y.left ↘ Spec (.of k)) := ‹IsSeparated Y.hom›
  exact (realizationTensorRight (X := Y) ((boundedConstructibleUpperStar Λ ℓ g).obj K)).app
      ((boundedConstructibleUpperStar Λ ℓ f).obj K) ≪≫
    (WeilComplex.nativeConstructibleTensor k ℓ Y.left).mapIso
      (((weilRealizationUpperStarIso ℓ f).app K).prod ((weilRealizationUpperStarIso ℓ g).app K))

set_option maxHeartbeats 600000 in
private lemma squareLE [Fact (ringChar k).Prime] (K : Db ℓ X.left) (hm : ArithmeticMixed ι X K)
    (v : ℝ) : ArithmeticWeightLE ι (2 * v) (X ⨯ X) (externalProduct ℓ (X := X) (Y := X) K K) ↔
      ArithmeticWeightLE ι v X K := by
  let Y := X ⨯ X
  let f : Y ⟶ X := prod.fst
  let g : Y ⟶ X := prod.snd
  let d : X ⟶ Y := prod.lift (𝟙 X) (𝟙 X)
  have hf : d.left ≫ f.left = 𝟙 X.left :=
    congrArg (fun t : X ⟶ X ↦ t.left) (prod.lift_fst (𝟙 X) (𝟙 X))
  have hg : d.left ≫ g.left = 𝟙 X.left :=
    congrArg (fun t : X ⟶ X ↦ t.left) (prod.lift_snd (𝟙 X) (𝟙 X))
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  have : LocallyOfFiniteType (Y.left ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType Y.hom)
  have : QuasiCompact (Y.left ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact Y.hom)
  have : IsSeparated (Y.left ↘ Spec (.of k)) := inferInstanceAs (IsSeparated Y.hom)
  exact squareViaSection f.left g.left d.left hf hg ((weilRealization k ℓ X).obj K)
    (ι := ι) hm _ (realizationPair f g K) v

private lemma dualBound (K D : Db ℓ X.left)
    (e : letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
         letI : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
         letI : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
         (weilRealization k ℓ X).obj D ≅ weilDual ((weilRealization k ℓ X).obj K)) (v : ℝ) :
    ArithmeticWeightGE ι v X K ↔ ArithmeticWeightLE ι (-v) X D := by
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  change (weilDual ((weilRealization k ℓ X).obj K)).IsMixedOfWeightsAtMost ι (-v) ↔
    ((weilRealization k ℓ X).obj D).IsMixedOfWeightsAtMost ι (-v)
  exact ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

end

set_option maxHeartbeats 900000 in
/-- The external square multiplies both bounds by two, given comparison of
arithmetic and Weil Verdier duality. -/
lemma squareBoundsOfDual {ℓ : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ →+* ℂ)
    (k : Type u) [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)] [Fact (ringChar k).Prime]
    (hd : ∀ (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
      [IsSeparated X.hom] (K : Db ℓ X.left),
      letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
      letI : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
      letI : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
      Nonempty ((weilRealization k ℓ X).obj (verdierDual ℓ (X := X) K) ≅
        weilDual ((weilRealization k ℓ X).obj K))) : SquareBounds ι k := by
  intro X _ _ _ K hm v
  refine ⟨squareLE K hm v, ?_⟩
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  let D := verdierDual ℓ (X := X) K
  let S := externalProduct ℓ (X := X) (Y := X) K K
  let T := externalProduct ℓ (X := X) (Y := X) D D
  let e := (hd X K).some
  let a := (weilRealization k ℓ (X ⨯ X)).mapIso (externalDualIso ℓ (X := X) K K) ≪≫
    (hd (X ⨯ X) S).some
  have hD : ArithmeticMixed ι X D := (WeilMixed ι).prop_of_iso e.symm
    (((mixedDual k ℓ ι X.left).1 ((weilRealization k ℓ X).obj K)).mpr hm)
  refine (dualBound (X := X ⨯ X) (ι := ι) S T a (2 * v)).trans ?_
  rw [← mul_neg]
  exact (squareLE D hD (-v)).trans (dualBound (X := X) K D e v).symm

end Langlands.Geometry.Perverse.WeightAmplification
