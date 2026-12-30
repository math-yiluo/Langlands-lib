import Langlands.Stabilization.Local.WeightedReal.CorrectedHeight
import Langlands.Stabilization.Local.WeightedReal.LogarithmicWeightProof
import Langlands.Stabilization.Local.WeightedReal.RealLeviCorrectionProof
import Langlands.Stabilization.Local.WeightedReal.CorrectionProductProof

/-! # The translated height family of the original face weight -/

noncomputable section

open CategoryTheory AlgebraicGeometry Classical Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.GMFamily
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted
open scoped CategoryTheory.MonObj Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
  {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

private lemma translated_family (hR : IsRootSet R) (ha : IsLeviSpace R a) (Y : Finset E → a)
    (hY : IsFamily R a (heightFamily a Y)) (z : a) :
    let Y' := fun S => z + Y S
    IsFamily R a (heightFamily a Y') ∧
      familyZeroValue R a (heightFamily a Y') = familyZeroValue R a (heightFamily a Y) := by
  intro Y'
  refine ⟨?_, ?_⟩
  · change IsFamily R a (heightFamily a ((fun _ => z) + Y))
    rw [heightFamily_add]
    refine isFamily_mul (isFamily_heightFamily_of_orthogonalHeights R a ?_) hY
    intro S _ T _ v _
    exact ⟨0, by simp⟩
  have : (𝓝[weightRegular R a] 0).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_weightRegular hR ha 0)
  have hc : Continuous fun Λ : StrongDual ℝ a => Complex.exp (-(Complex.I * (Λ z : ℂ))) :=
    Complex.continuous_exp.comp ((continuous_const.mul
      (Complex.continuous_ofReal.comp (ContinuousLinearMap.apply ℝ ℝ z).continuous)).neg)
  have ht : Tendsto (fun Λ : StrongDual ℝ a => Complex.exp (-(Complex.I * (Λ z : ℂ))))
      (𝓝 0) (𝓝 1) := by simpa using hc.tendsto 0
  have hl := (ht.mono_left nhdsWithin_le_nhds).mul (PrimeProduct.family_limit hR ha hY)
  rw [one_mul] at hl
  exact Tendsto.limUnder_eq (hl.congr fun Λ =>
    (cM_heightFamily_shift (H' := Y') (H := Y) (z := z) (fun _ _ => rfl) Λ).symm)

private lemma corrected_family (X : RealJData D R a) (p : rationalPoints M) (H : a)
    (g : rationalPoints G) : heightFamily a (X.correctedHeight p H g) =
      familyMul a ((X.correction p).arthurFamily H) (X.heightFamilyAt g) := by
  funext P Λ
  simp only [RealJData.correctedHeight, RealJData.heightFamilyAt, heightFamily, familyMul,
    RealCorrection.arthurFamily, correctionFamily, rootCorrection, ← Complex.exp_sum,
    ← Complex.exp_add, map_sub, map_sum, map_smul, smul_eq_mul, Complex.ofReal_sub,
    Complex.ofReal_sum, mul_sub, Finset.mul_sum, neg_sub]
  apply congrArg Complex.exp
  rw [sub_eq_add_neg, add_left_inj]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

theorem correctedHeight (X : RealJData D R a) (p : rationalPoints M) :
    CorrectedHeightStatement X p := by
  unfold CorrectedHeightStatement
  intro C T hline hg hr hi Q H g z U h n
  have hR := X.A.roots
  have ha := X.A.flat
  have hU : IsRootSet U := isRootSet_leviRoots hR Q.property
  have hA : IsLeviSpace U a := isLeviSpace_leviRoots_of_mem_faces hR ha Q.property
  have ho : IsFamily R a (C.arthurFamily H) := by
    have hQ : (∅ : Finset E) ∈ faces R a :=
      mem_faces_iff.mpr ⟨0, zero_mem _, by simp [posSet]⟩
    have hL : faceSpace R a ∅ ∈ leviSpaces R a := Finset.mem_image.mpr ⟨_, hQ, rfl⟩
    have hf := ((realLeviCorrection C hR ha hline hg hr hi _ hL).2.1 C.original
      (Or.inl rfl) (expRootBase H)).1
    rw [RootProduct.face_roots hR ha hQ] at hf
    simpa [leviRoots, RealCorrection.arthurFamily] using hf
  have hv : IsFamily R a (X.heightFamilyAt g) := by
    apply isFamily_heightFamily
    intro S hS T hT v hv
    obtain ⟨t, ht, he⟩ := X.A.positive g ⟨S, hS⟩ ⟨T, hT⟩ v hv
    refine ⟨t, ht, ?_⟩
    simp only [Pi.neg_apply, RealJData.chamberHeight, dite_eq_left hS, dite_eq_left hT, neg_sub_neg]
    exact he
  let Y := fun S => X.correctedHeight p H g (Q.val ∪ S)
  have hY : IsFamily U a (heightFamily a Y) := by
    have he := corrected_family X p H g
    exact isFamily_union hR Q.property (he.symm ▸ isFamily_mul ho hv :
      IsFamily R a (heightFamily a (X.correctedHeight p H g)))
  have he : familyZeroValue U a (heightFamily a Y) = X.arthurFaceWeight p H Q.val g := by
    change familyZeroValue U a (fun S => heightFamily a (X.correctedHeight p H g) (Q.val ∪ S)) = _
    rw [corrected_family]
    exact ((correctionProduct R a C.original (expRootBase H) _ hR ha ho hv).2 Q.val Q.property).2
  obtain ⟨hf, he'⟩ := translated_family hU hA Y hY z
  have hw : X.arthurFaceWeight p H Q.val g = familyZeroValue U a (heightFamily a h) :=
    he.symm.trans he'.symm
  refine ⟨hf, hw, fun Λ hΛ => ?_⟩
  rw [hw]
  refine (logarithmicWeight U a hU hA Λ hΛ).1 (fun S => -(Complex.I * (Λ (h S) : ℂ)))
    _ hf (fun S _ t => ?_)
  simp only [heightFamily, smul_apply, smul_eq_mul, Complex.ofReal_mul]
  congr 1
  ring

end Langlands.Stabilization.Local.WeightedReal
