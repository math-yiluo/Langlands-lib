import Langlands.Geometry.Perverse.WeightAmplification
import Langlands.Geometry.Perverse.MixedSubquotientsProof
import Langlands.Geometry.Perverse.FiniteWeightDetectionProof
import WeilConjectures.WeilSheaf.HomologySequence

/-! # Subobject and quotient estimates from affine étale tests -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj CategoryTheory.Pretriangulated.Opposite

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ι : PadicAlgCl ℓ →+* ℂ)

section

variable {X : Scheme.{u}} [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- Compactly supported cohomology of the pullback on affine étale tests,
viewed as a Weil sheaf on the point. -/
def OnTests (K : WeilComplex k ℓ X) (i : ℤ)
    (P : ObjectProperty (WeilSheaf k ℓ (Spec (.of k)))) : Prop :=
  ∀ (U : Scheme.{u}) [U.Over (Spec (.of k))] [LocallyOfFiniteType (U ↘ Spec (.of k))]
    [QuasiCompact (U ↘ Spec (.of k))] [IsSeparated (U ↘ Spec (.of k))] [IsAffine U]
    (j : U ⟶ X) [j.IsOver (Spec (.of k))] [Etale j],
    P ((WeilComplex.homologySheaf i).obj
      ((WeilComplex.derivedLowerShriek k ℓ (U ↘ Spec (.of k))).obj
        ((WeilComplex.upperStar j).obj K)))

/-- Sufficiency in the compact support form of the affine weight criterion. -/
def DetectsUpper (K : WeilComplex k ℓ X) : Prop :=
  WeilMixed ι K → ∀ w : ℝ, OnTests K 0 (fun F ↦ F.IsMixedOfWeightsAtMost ι w) →
    K.IsMixedOfWeightsAtMost ι w

variable [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]

lemma onTests_of_bound {K : WeilComplex k ℓ X} {w : ℝ} (h : K.IsMixedOfWeightsAtMost ι w) :
    OnTests K 0 (fun F ↦ F.IsMixedOfWeightsAtMost ι w) := by
  intro U _ _ _ _ _ j _ _
  have hU := (finiteWeightDetection k ℓ ι U X j).1 K w h
  simpa only [Int.cast_zero, add_zero] using (hU.derivedLowerShriek (U ↘ Spec (.of k))) 0

omit [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))] in
lemma onTests_first (T : Triangle (WeilComplex k ℓ X)) (ht : T ∈ distTriang _)
    (hz : OnTests T.obj₃ (-1) IsZero) {w : ℝ}
    (hb : OnTests T.obj₂ 0 (fun F ↦ F.IsMixedOfWeightsAtMost ι w)) :
    OnTests T.obj₁ 0 (fun F ↦ F.IsMixedOfWeightsAtMost ι w) := by
  intro U _ _ _ _ _ j _ _
  let F := WeilComplex.upperStar (k₀ := k) (l := ℓ) j ⋙
    WeilComplex.derivedLowerShriek k ℓ (U ↘ Spec (.of k))
  let S := F.mapTriangle.obj T
  have hs : S ∈ distTriang _ := F.map_distinguished T ht
  have h₀ : IsZero ((WeilComplex.homologySheaf (-1)).obj S.obj₃) := hz U j
  have hm : Mono ((WeilComplex.homologySheaf 0).map S.mor₁) :=
    (WeilComplex.homologySheaf_exact₁ S (-1) 0 hs (by decide)).mono_g (h₀.eq_of_src _ _)
  exact WeilSheaf.IsMixedOfWeightsAtMost.of_mono ((WeilComplex.homologySheaf 0).map S.mor₁)
    (hb U j)

end

/-- The degree minus one Artin vanishing used on the two sides of a heart sequence. -/
def TestVanishing (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] : Prop :=
  ∀ (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (A : Heart ℓ X.left),
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
    letI : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
    letI : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
    let K := (weilRealization k ℓ X).obj A.obj
    OnTests K (-1) IsZero ∧ OnTests (weilDual K) (-1) IsZero

/-- The affine criterion on realizations of perverse sheaves and on their duals. -/
def TestDetection (k : Type u) [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)] : Prop :=
  ∀ (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (A : Heart ℓ X.left),
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
    letI : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
    letI : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
    let K := (weilRealization k ℓ X).obj A.obj
    DetectsUpper ι K ∧ DetectsUpper ι (weilDual K)

set_option maxHeartbeats 1000000 in
theorem oneSided_of_tests (hz : TestVanishing k ℓ) (hd : TestDetection ι k) :
    OneSided ι k := by
  intro X _ _ _ A B f w
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  let := abelianMiddle k (.inl inferInstance) ℓ Fact.out X.left X.hom
  have hc := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0
  obtain ⟨c, ht⟩ := weilRealization_triangulated ℓ X
  let R := weilRealization k ℓ X
  constructor
  · intro hf hB
    have he : (ShortComplex.cokernelSequence f).ShortExact :=
      .mk' (ShortComplex.cokernelSequence_exact _) hf inferInstance
    obtain ⟨δ, hδ⟩ := (heart_shortExact_iff ℓ hc _).mp he
    have hm : ArithmeticMixed ι X B.obj := ⟨w, hB⟩
    exact (hd X A).1 (hm.of_mono f) w (onTests_first ι _ (R.map_distinguished _ hδ)
      (hz X (cokernel f)).1 (onTests_of_bound ι hB))
  · intro hf hA
    have he : (ShortComplex.kernelSequence f).ShortExact :=
      .mk' (ShortComplex.kernelSequence_exact _) inferInstance hf
    obtain ⟨δ, hδ⟩ := (heart_shortExact_iff ℓ hc _).mp he
    have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ)
      (X.left ↘ Spec (.of k))
    obtain ⟨d, hD⟩ := WeilComplex.exists_commShift_isTriangulated_verdierDual k ℓ X.left
    let D := WeilComplex.verdierDual k ℓ X.left
    have hm : ArithmeticMixed ι X A.obj :=
      ((mixedDual k ℓ ι X.left).1 (R.obj A.obj)).mp ⟨-w, hA⟩
    exact (hd X B).2 (((mixedDual k ℓ ι X.left).1 (R.obj B.obj)).mpr (hm.of_epi f)) (-w)
      (onTests_first ι _ (D.map_distinguished _ (op_distinguished _ (R.map_distinguished _ hδ)))
        (hz X (kernel f)).2 (onTests_of_bound ι hA))

end Langlands.Geometry.Perverse.WeightAmplification
