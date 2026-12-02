import Langlands.Correspondence.Laumon.KernelAcyclicity
import Langlands.AlgebraicGeometry.ProEtaleZeroExtensionDisjointPullback

/-!
# The special restriction of the kernel on the chart at infinity

The extended kernel `B̄_K[1]` on `D × D'` is extended by zero along `D × A' ↪ D × D'`. The
special fibre of the strict chart at `∞'` maps into `D × D'` over the point `∞'`, outside
`D × A'`, so the pullback of the kernel to that special fibre is zero.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Geometry

variable (k : Type u) [Field k]

/-- A point of the chart at infinity `y ↦ [1 : y]` of `D'` on which the coordinate `y` vanishes
lies outside the affine chart `A' ⊆ D'`. -/
theorem preimage_affineChart_of_infinityChart_eval_zero {R : Type u} [CommRing R]
    (φ : Polynomial k →+* R) (hφ : φ Polynomial.X = 0) :
    ((Spec.map (CommRingCat.ofHom φ) ≫ (affineLine.isoSpecPolynomial k).inv) ≫
      ProjectiveLine.infinityChart (Spec (.of k))) ⁻¹ᵁ
        (ProjectiveLine.affineChart (Spec (.of k))).opensRange = ⊥ := by
  rw [Scheme.Hom.comp_preimage, ProjectiveLine.infinityChart_preimage_opensRange_affineChart,
    Scheme.preimage_basicOpen_top, specMap_comp_isoSpecPolynomial_inv k (R := .of R) φ,
    AffineSpace.homOfVector_appTop_coord, hφ, map_zero, Scheme.basicOpen_zero]

/-- The three-step form of `preimage_affineChart_of_infinityChart_eval_zero`. -/
theorem preimage_affineChart_of_infinityChart_comp_eval_zero {A B R : Type u} [CommRing A]
    [CommRing B] [CommRing R] (c : Polynomial k →+* A) (ι : A →+* B) (r : B →+* R)
    (h : r (ι (c Polynomial.X)) = 0) :
    (Spec.map (CommRingCat.ofHom r) ≫ Spec.map (CommRingCat.ofHom ι) ≫
      (Spec.map (CommRingCat.ofHom c) ≫ (affineLine.isoSpecPolynomial k).inv) ≫
        ProjectiveLine.infinityChart (Spec (.of k))) ⁻¹ᵁ
      (ProjectiveLine.affineChart (Spec (.of k))).opensRange = ⊥ := by
  have e : Spec.map (CommRingCat.ofHom r) ≫ Spec.map (CommRingCat.ofHom ι) ≫
      (Spec.map (CommRingCat.ofHom c) ≫ (affineLine.isoSpecPolynomial k).inv) ≫
        ProjectiveLine.infinityChart (Spec (.of k)) =
      (Spec.map (CommRingCat.ofHom (r.comp (ι.comp c))) ≫ (affineLine.isoSpecPolynomial k).inv) ≫
        ProjectiveLine.infinityChart (Spec (.of k)) := by
    simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  rw [e]
  exact preimage_affineChart_of_infinityChart_eval_zero k (r.comp (ι.comp c))
    (by rw [RingHom.comp_apply, RingHom.comp_apply]; exact h)

/-- The residue of the uniformizer of the strict trait vanishes. -/
private theorem strictResidue_endChartCoordinate_X :
    strictResidue k (endStrictRingHom k (endChartCoordinate k .dualInfinity Polynomial.X)) = 0 := by
  have hX : endChartCoordinate k .dualInfinity Polynomial.X = endUniformizer k .zero :=
    Polynomial.eval₂_X _ _
  rw [hX]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

/-- The special point of the strict trait at `∞'` maps to `∞'`: its preimage of the affine chart
`A' ⊆ D'` is empty. -/
theorem strictTraitSpecialPoint_preimage_affineChart :
    (strictTraitSpecialPoint k ≫ Spec.map (CommRingCat.ofHom (endStrictRingHom k)) ≫
      infiniteFourierTargetTrait k) ⁻¹ᵁ (ProjectiveLine.affineChart (Spec (.of k))).opensRange =
      ⊥ :=
  preimage_affineChart_of_infinityChart_comp_eval_zero k (endChartCoordinate k .dualInfinity)
    (endStrictRingHom k) (strictResidue k) (strictResidue_endChartCoordinate_X k)

/-- In the iterated pullback `(X ×_Y B ×_B B') ×_{B'} Z`, the map to `X` followed by `p : X → Y`
equals the map to `Z` followed by `Z → B' → B → Y`. -/
theorem pullback_fst_comp_pullback_fst_comp_eq {X Y B B' Z : Scheme.{u}} (p : X ⟶ Y)
    (b : B ⟶ Y) (φ : B' ⟶ B) (s : Z ⟶ B') :
    pullback.fst (pullback.snd (pullback.snd p b) φ) s ≫
        (pullback.fst (pullback.snd p b) φ ≫ pullback.fst p b) ≫ p =
      pullback.snd (pullback.snd (pullback.snd p b) φ) s ≫ s ≫ φ ≫ b := by
  simp only [Category.assoc, pullback.condition, pullback.condition_assoc]

/-- The special fibre of the strict chart at `∞'` maps to `D × D'` over the special point of the
strict trait: its composite with the projection `D × D' → D'` factors through
`Spec (R^nr/(t)) → S^nr → S_∞' → D'`. -/
theorem fourierChartSpecialToArithmetic_comp_infiniteFourierProjection :
    fourierChartSpecialToArithmetic (infiniteFourierProjection k) (infiniteFourierTargetTrait k) ≫
        infiniteFourierProjection k =
      pullback.snd (strictChartStructure (endStrictRingHom k)
          (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k)))
          (strictTraitSpecialPoint k) ≫
        strictTraitSpecialPoint k ≫ Spec.map (CommRingCat.ofHom (endStrictRingHom k)) ≫
          infiniteFourierTargetTrait k :=
  pullback_fst_comp_pullback_fst_comp_eq (infiniteFourierProjection k)
    (infiniteFourierTargetTrait k) (Spec.map (CommRingCat.ofHom (endStrictRingHom k)))
    (strictTraitSpecialPoint k)

/-- The special fibre of the strict chart at `∞'` misses the open `D × A' ⊆ D × D'`. -/
theorem disjoint_range_fourierCompletionChart_infiniteSpecial :
    Disjoint (Set.range (fourierCompletionChart k).left.base)
      (Set.range (fourierChartSpecialToArithmetic (infiniteFourierProjection k)
        (infiniteFourierTargetTrait k)).base) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨w, hw⟩
  have hj : (fourierCompletionChart k).left ≫ infiniteFourierProjection k =
      (Scheme.overProjectiveLineProj (fourierLine k)).left ≫
        ProjectiveLine.affineChart (Spec (.of k)) :=
    (Scheme.isPullback_overProjectiveLineMap (fourierDualChart k)).w
  have h1 : (fourierChartSpecialToArithmetic (infiniteFourierProjection k)
      (infiniteFourierTargetTrait k) ≫ infiniteFourierProjection k) w ∈
        (ProjectiveLine.affineChart (Spec (.of k))).opensRange := by
    have e : (fourierChartSpecialToArithmetic (infiniteFourierProjection k)
        (infiniteFourierTargetTrait k) ≫ infiniteFourierProjection k) w =
        ((fourierCompletionChart k).left ≫ infiniteFourierProjection k) u := by
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hw]
    rw [e, hj]
    exact ⟨_, rfl⟩
  rw [fourierChartSpecialToArithmetic_comp_infiniteFourierProjection] at h1
  have h2 : (pullback.snd _ (strictTraitSpecialPoint k)) w ∈
      (strictTraitSpecialPoint k ≫ Spec.map (CommRingCat.ofHom (endStrictRingHom k)) ≫
        infiniteFourierTargetTrait k) ⁻¹ᵁ (ProjectiveLine.affineChart (Spec (.of k))).opensRange :=
    h1
  rw [strictTraitSpecialPoint_preimage_affineChart] at h2
  simp at h2

end Geometry

section Kernel

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- **The special restriction of the kernel at `∞'` vanishes** (part (2) of
`InfiniteFourierChartAcyclicityStatement`): the pullback of `B̄_K[1]` to the special fibre of the
strict chart at `∞'` is zero, for every character `ψ` and every bounded constructible `K`. -/
theorem isZero_infiniteFourierChartKernel_special (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    IsZero (L(((traitNearbyModel (endStrictRingHom k)
        (fourierTraitProjection (infiniteFourierProjection k)
          (infiniteFourierTargetTrait k))).i)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
      (strictChartPullback (Profinite.padicAlgClRingObj ℓ) (endStrictRingHom k)
        (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
        (infiniteFourierChartKernel ℓ ψ K))) :=
  (Langlands.ProEtale.isZero_leftDerivedUpperStar_obj_shift_openImmersionLowerShriek
    (Profinite.padicAlgClRingObj ℓ) (fourierCompletionChart k).left
    (fourierChartSpecialToArithmetic (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
    (disjoint_range_fourierCompletionChart_infiniteSpecial k)
    ((fourierKernelZeroExtension k ℓ ψ).obj K).obj 1).of_iso
    (((leftDerivedUpperStarComp (Profinite.padicAlgClRingObj ℓ) _ _).app _ ≪≫
      L(((traitNearbyModel (endStrictRingHom k)
        (fourierTraitProjection (infiniteFourierProjection k)
          (infiniteFourierTargetTrait k))).i)^*⟦Profinite.padicAlgClRingObj ℓ⟧).mapIso
        ((leftDerivedUpperStarComp (Profinite.padicAlgClRingObj ℓ) _ _).app _)).symm)

end Kernel

end Langlands.Henniart.Laumon
