import Langlands.Correspondence.Laumon.FiniteFourierChartReductionStatement
import Langlands.Correspondence.Laumon.ChartSpecializationTwist
import Langlands.Correspondence.Laumon.ArithmeticFourierKernelDualizable

/-!
# Acyclicity on the finite Fourier chart from the specialization of constant families

This module proves `FiniteFourierChartAcyclicityReductionStatement`: the invertibility of the
specialization maps of constant families on the affine line
(`AffineLineConstantFamilySpecializationStatement`) implies
`FiniteFourierChartAcyclicityStatement`, the vanishing of the vanishing cycles of the
shifted Fourier kernel on the open `A × s̄_a` of the special fibre of the finite chart
(Laumon 1987, (2.3.2.1)(i)).

Let `S_a = Spec (endRing κ)` be the target trait of the branch `a` and
`X₁ = (A × A') ×_{A'} S_a` the affine part of the finite chart `(D × A') ×_{A'} S_a`. The proof
restricts the vanishing cycles to the special fibre of `X₁` (nearby cycles commute with
restriction to an open), identifies the restricted kernel with `(Lg^*K ⊗ M)[1]` for the
projection `g : X₁ ⟶ A` and the pullback `M` of the Artin–Schreier kernel, and concludes with the
compatibility of specialization with shifts and with tensoring by the dualizable `M`, and with
the premise for the constant family `X₁ = A ×_k S_a`.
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

variable (k : Type u) [Field k] {κ : Type u} [Field κ] [Algebra k κ] (a : κ)

/-- The affine part `(A × A') ×_{A'} S_a` of the finite chart at the target trait `S_a`. -/
abbrev finiteFourierAffineChart : Scheme.{u} :=
  pullback (fourierSecondProjection k).left (finiteFourierTargetTrait k κ a)

/-- The open immersion of the affine part into the finite chart `(D × A') ×_{A'} S_a`. -/
def finiteFourierAffineChartMap :
    finiteFourierAffineChart k a ⟶
      pullback (finiteFourierProjection k) (finiteFourierTargetTrait k κ a) :=
  pullback.map _ _ _ _ (fourierProjectionCompactification k).i (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id]; exact (fourierProjectionCompactification k).comm)
    (by rw [Category.comp_id, Category.id_comp])

/-- The open immersion of the affine part is a map over the target trait. -/
theorem finiteFourierAffineChartMap_snd :
    finiteFourierAffineChartMap k a ≫
        pullback.snd (finiteFourierProjection k) (finiteFourierTargetTrait k κ a) =
      pullback.snd (fourierSecondProjection k).left (finiteFourierTargetTrait k κ a) :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- The open immersion of the affine part lies over the inclusion `A × A' ⟶ D × A'`. -/
theorem finiteFourierAffineChartMap_fst :
    finiteFourierAffineChartMap k a ≫
        pullback.fst (finiteFourierProjection k) (finiteFourierTargetTrait k κ a) =
      pullback.fst (fourierSecondProjection k).left (finiteFourierTargetTrait k κ a) ≫
        (fourierProjectionCompactification k).i :=
  pullback.lift_fst _ _ _

/-- The affine part of the finite chart is the preimage of `A × A'` in the finite chart. -/
theorem isPullback_finiteFourierAffineChartMap :
    IsPullback (finiteFourierAffineChartMap k a)
      (pullback.fst (fourierSecondProjection k).left (finiteFourierTargetTrait k κ a))
      (pullback.fst (finiteFourierProjection k) (finiteFourierTargetTrait k κ a))
      (fourierProjectionCompactification k).i :=
  isPullback_pullbackMap_fst (finiteFourierTargetTrait k κ a)
    (fourierProjectionCompactification k).i (fourierProjectionCompactification k).comm.symm

/-- The affine part of the finite chart is an open subscheme, as a base change of the open
immersion `A × A' ⟶ D × A'`. -/
instance : IsOpenImmersion (finiteFourierAffineChartMap k a) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isPullback_finiteFourierAffineChartMap k a).flip inferInstance

/-- The open `A × s̄_a` of the special fibre of the finite chart is the special fibre of the
affine part. -/
theorem finiteFourierAffineSpecialOpen_eq :
    finiteFourierAffineSpecialOpen k a =
      (strictChartSpecialMap (endStrictRingHom κ) (finiteFourierAffineChartMap k a)
        (finiteFourierAffineChartMap_snd k a)).opensRange := by
  let ι := endStrictRingHom κ
  let u := finiteFourierAffineChartMap k a
  let hu := finiteFourierAffineChartMap_snd k a
  have eA := @opensRange_eq_preimage_of_isPullback _ _ _ _ _ _ _ _
    (isOpenImmersion_strictChartMap ι u hu) (isOpenImmersion_strictChartSpecialMap ι u hu)
    (isPullback_strictChartSpecialMap ι u hu).flip
  have eB := @opensRange_eq_preimage_of_isPullback _ _ _ _ _ _ _ _ inferInstance
    (isOpenImmersion_strictChartMap ι u hu) (isPullback_strictChartMap ι u hu)
  have eC := opensRange_eq_preimage_of_isPullback (isPullback_finiteFourierAffineChartMap k a)
  refine Eq.trans ?_ (eA.trans (congrArg
    (fun U ↦ (traitNearbyModel ι
      (pullback.snd (finiteFourierProjection k) (finiteFourierTargetTrait k κ a))).i ⁻¹ᵁ U)
    (eB.trans (congrArg (fun U ↦ strictChartProjection ι
      (pullback.snd (finiteFourierProjection k) (finiteFourierTargetTrait k κ a)) ⁻¹ᵁ U)
      eC)))).symm
  rfl

/-- The affine part of the finite chart, with its projections to the source line `A` and to the
target trait `S_a`, is the base change of `A ⟶ Spec k` along the map `S_a ⟶ Spec k` given by
`k → κ → endRing κ`: the composite `S_a ⟶ A' ⟶ Spec k` is that map. -/
theorem isPullback_finiteFourierAffineChart :
    IsPullback
      (pullback.fst (fourierSecondProjection k).left (finiteFourierTargetTrait k κ a) ≫
        affinePlane.fst k)
      (pullback.snd (fourierSecondProjection k).left (finiteFourierTargetTrait k κ a))
      (affineLine k ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom ((endConstantHom κ).comp (algebraMap k κ)))) := by
  have h₂ : IsPullback (affinePlane.fst k) (affinePlane.snd k) (affineLine k ↘ Spec (.of k))
      (affineLine k ↘ Spec (.of k)) :=
    IsPullback.of_hasPullback _ _
  have hb : finiteFourierTargetTrait k κ a ≫ affineLine k ↘ Spec (.of k) =
      Spec.map (CommRingCat.ofHom ((endConstantHom κ).comp (algebraMap k κ))) := by
    change Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom
        ((endConstantHom κ).comp (algebraMap k κ))
        (endConstantHom κ a + endUniformizer κ .dualZero))) ≫
      ((affineLine.isoSpecPolynomial k).inv ≫ affineLine k ↘ Spec (.of k)) = _
    rw [affineLine.isoSpecPolynomial_inv_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext r
    simp
  have h := (IsPullback.of_hasPullback (fourierSecondProjection k).left
    (finiteFourierTargetTrait k κ a)).paste_horiz h₂
  rw [hb] at h
  exact h

end Geometry

section Kernel

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- On the open `A × A'` of `D × A'`, the extended kernel `B_K` restricts to
`pr₁^*K ⊗ Lψ(xx')`. -/
def finiteFourierKernelRestrictionIso (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    L(((fourierProjectionCompactification k).i)^*⟦Λ⟧).obj
        ((fourierKernelZeroExtension k ℓ ψ).obj K).obj ≅
      L(((fourierFirstProjection k).left)^*⟦Λ⟧).obj K.obj ⊗
        (arithmeticFourierKernel k ℓ ψ).obj :=
  (boundedConstructible _).ι.mapIso (asIso
    ((boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction Λ ℓ
      ((fourierProjectionCompactification k).overI (f := fourierSecondProjection k))).unit.app
        ((tensorRight (arithmeticFourierKernel k ℓ ψ)).obj
          ((boundedConstructibleUpperStar Λ ℓ (fourierFirstProjection k)).obj K)))).symm

/-- The specialization map of the affine part of the finite chart for the constant family
`Lg^*K`, under `AffineLineConstantFamilySpecializationStatement`. -/
theorem isIso_chartSpecialization_finiteFourierAffineChart
    (hprem : AffineLineConstantFamilySpecializationStatement.{u}) {κ : Type u} [Field κ]
    [Algebra k κ] [Finite κ] (a : κ) (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    IsIso (chartSpecialization Λ (ι := endStrictRingHom κ)
      (pullback.snd (fourierSecondProjection k).left (finiteFourierTargetTrait k κ a))
      (strictChartPullback Λ (endStrictRingHom κ)
        (pullback.snd (fourierSecondProjection k).left (finiteFourierTargetTrait k κ a))
        (L((pullback.fst (fourierSecondProjection k).left (finiteFourierTargetTrait k κ a) ≫
          affinePlane.fst k)^*⟦Λ⟧).obj K.obj))) :=
  hprem k ℓ κ _ _ _ (isPullback_finiteFourierAffineChart k a) K

end Kernel

/-- **Acyclicity on the finite chart from constant families**:
`AffineLineConstantFamilySpecializationStatement` implies
`FiniteFourierChartAcyclicityStatement`. -/
theorem finiteFourierChartAcyclicityReduction :
    FiniteFourierChartAcyclicityReductionStatement.{u} := by
  intro hprem k _ _ ℓ _ _ ψ κ _ _ _ a K
  let ι := endStrictRingHom κ
  let c := fourierProjectionCompactification k
  let b := finiteFourierTargetTrait k κ a
  let h := (fourierSecondProjection k).left
  let u := finiteFourierAffineChartMap k a
  let hu := finiteFourierAffineChartMap_snd k a
  let f₁ := pullback.snd h b
  let pr := strictChartProjection ι f₁
  let m := pr ≫ pullback.fst h b
  let g := pullback.fst h b ≫ affinePlane.fst k
  let W := (arithmeticFourierKernel k ℓ ψ).obj
  let Kpr := L(((fourierFirstProjection k).left)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj K.obj
  let Y := strictChartPullback (Profinite.padicAlgClRingObj ℓ) ι f₁
    (L((g)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj K.obj)
  let W' := L((m)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj W
  refine (isZero_upperStar_vanishingCycles_iff (Profinite.padicAlgClRingObj ℓ) (ι := ι) u hu _
    (finiteFourierAffineSpecialOpen_eq k a) _).2 ?_
  have hY : IsIso (chartSpecialization (Profinite.padicAlgClRingObj ℓ) f₁ Y) :=
    isIso_chartSpecialization_finiteFourierAffineChart ℓ hprem a K
  have hW' : IsDualizable W' := isDualizable_upperStar_arithmeticFourierKernel ψ m
  have hYW := isIso_chartSpecialization_shift (Profinite.padicAlgClRingObj ℓ) f₁
    (isIso_chartSpecialization_tensor (Profinite.padicAlgClRingObj ℓ) f₁ hY hW') 1
  have hfst := finiteFourierAffineChartMap_fst k a
  have hg : pr ≫ g = m ≫ (fourierFirstProjection k).left := (Category.assoc _ _ _).symm
  let X1 := ((fourierKernelZeroExtension k ℓ ψ).obj K).obj
  let e : strictChartPullback (Profinite.padicAlgClRingObj ℓ) ι f₁
      (L((u)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj (finiteFourierChartKernel ℓ ψ a K)) ≅
      (shiftFunctor _ (1 : ℤ)).obj (Y ⊗ W') :=
    L((pr)^*⟦Profinite.padicAlgClRingObj ℓ⟧).mapIso
        ((leftDerivedUpperStarCompOfEq (Profinite.padicAlgClRingObj ℓ) hfst).symm.app
            (X1⟦(1 : ℤ)⟧) ≪≫
          (leftDerivedUpperStarComp (Profinite.padicAlgClRingObj ℓ) (pullback.fst h b) c.i).app
            (X1⟦(1 : ℤ)⟧)) ≪≫
      (leftDerivedUpperStarComp (Profinite.padicAlgClRingObj ℓ) pr (pullback.fst h b)).symm.app _ ≪≫
      L((m)^*⟦Profinite.padicAlgClRingObj ℓ⟧).mapIso
        ((L((c.i)^*⟦Profinite.padicAlgClRingObj ℓ⟧).commShiftIso (1 : ℤ)).app X1) ≪≫
      (L((m)^*⟦Profinite.padicAlgClRingObj ℓ⟧).commShiftIso (1 : ℤ)).app _ ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso
        (L((m)^*⟦Profinite.padicAlgClRingObj ℓ⟧).mapIso (finiteFourierKernelRestrictionIso ℓ ψ K) ≪≫
          (Functor.Monoidal.μIso L((m)^*⟦Profinite.padicAlgClRingObj ℓ⟧) Kpr W).symm ≪≫
          whiskerRightIso
            ((leftDerivedUpperStarComp (Profinite.padicAlgClRingObj ℓ) m
                (fourierFirstProjection k).left).symm.app K.obj ≪≫
              (leftDerivedUpperStarCompOfEq (Profinite.padicAlgClRingObj ℓ) hg).app K.obj) W')
  exact (isIso_chartSpecialization_iff_of_iso _ f₁ e).2 hYW

end Langlands.Henniart.Laumon
