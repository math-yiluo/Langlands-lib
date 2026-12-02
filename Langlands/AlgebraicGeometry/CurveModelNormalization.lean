import Langlands.AlgebraicGeometry.CurveModelNormalizationAffine
import Langlands.AlgebraicGeometry.DvrAffineReducedFibre.TotalFractions
import Langlands.AlgebraicGeometry.DvrStableNormalization.AffineHypotheses
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Normal
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Affine

/-! # Normalization of a model with smooth generic fibre over a DVR -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct TopologicalSpace

namespace Langlands.AlgebraicGeometry

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private theorem affineOpen_algebra_hypotheses {X : Scheme.{u}} (p : X ⟶ Spec (.of R))
    [Flat p] [LocallyOfFiniteType p] [Smooth (pullback.snd p (Spec.algebraMap R (FractionRing R)))]
    (V : X.affineOpens) :
    let Z : Over (Spec (.of R)) := Over.mk (V.1.ι ≫ p)
    let D := Γ(Z.left, ⊤)
    letI := (DvrStableNormalization.globalAlgebraMap Z).toAlgebra
    Module.Flat R D ∧ Algebra.FiniteType R D ∧
      Algebra.Smooth (FractionRing R) (FractionRing R ⊗[R] D) := by
  intro Z D
  let := (DvrStableNormalization.globalAlgebraMap Z).toAlgebra
  have : IsAffine Z.left := V.2
  have : Flat Z.hom := inferInstanceAs (Flat (V.1.ι ≫ p))
  have : LocallyOfFiniteType Z.hom := inferInstanceAs (LocallyOfFiniteType (V.1.ι ≫ p))
  have : Smooth (pullback.snd Z.hom (Spec.algebraMap R (FractionRing R))) := by
    change Smooth (pullback.snd (V.1.ι ≫ p) _)
    rw [← pullbackRightPullbackFstIso_inv_snd_snd]
    infer_instance
  exact ⟨DvrStableNormalization.flat_globalAlgebraMap Z,
    DvrStableNormalization.finiteType_globalAlgebraMap Z,
    DvrStableNormalization.smooth_globalAlgebraMap Z⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- The absolute normalization is finite on a flat model with smooth generic
fibre, locally of finite type over a DVR. -/
theorem isFinite_normalization_of_smoothGenericFibre_dvr {X : Scheme.{u}} [IsReduced X]
    (p : X ⟶ Spec (.of R)) [Flat p] [LocallyOfFiniteType p]
    [Smooth (pullback.snd p (Spec.algebraMap R (FractionRing R)))]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite) :
    IsFinite (X.stacksNormalization hX) := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsFinite)
    (f := X.stacksNormalization hX) (fun V : X.affineOpens => V.1) (iSup_affineOpens_eq_top X)]
  intro V
  let Z : Over (Spec (.of R)) := Over.mk (V.1.ι ≫ p)
  let D := Γ(Z.left, ⊤)
  have : IsAffine Z.left := V.2
  let : Algebra R D := (DvrStableNormalization.globalAlgebraMap Z).toAlgebra
  obtain ⟨hflat, hft, hsm⟩ := affineOpen_algebra_hypotheses R p V
  have : Module.Finite D (integralClosure D (D ⊗[R] FractionRing R)) :=
    (finite_and_baseChange_integralClosure_genericFibre_dvr R D).1
  have : IsIntegrallyClosed (D ⊗[R] FractionRing R) :=
    DvrAffineReducedFibre.isIntegrallyClosed_genericFibre R D
  let N := integralClosure D (FractionRing D)
  have hfin : Module.Finite D N := Module.Finite.equiv
    (DvrAffineReducedFibre.integralClosureGenericFibreEquivTotalFractions R D).toLinearEquiv
  have : IsFinite (Spec.algebraMap D N) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hfin)
  let e : Spec (.of D) ≅ V.1.toScheme := Z.left.isoSpec.symm
  have heq : X.stacksNormalization hX ∣_ V.1 =
      ((preimageNormalizationIsoSpecIntegralClosure hX V.1 e).hom ≫
        Spec.algebraMap D N) ≫ e.hom := by
    rw [preimageNormalizationIsoSpecIntegralClosure_hom_comp]
    simp
  rw [heq]
  infer_instance

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- Smoothness for a specified generic fibre gives smoothness over the
canonical fraction field. -/
theorem smooth_genericFibre_of_isPullback {K : Type u} [Field K] [Algebra R K]
    [IsFractionRing R K] {C X : Scheme.{u}} (p : X ⟶ Spec (.of R))
    (c : C ⟶ Spec (.of K)) [Smooth c] {i : C ⟶ X}
    (h : IsPullback i c p (Spec.algebraMap R K)) :
    Smooth (pullback.snd p (Spec.algebraMap R (FractionRing R))) := by
  let a := IsLocalization.algEquiv (nonZeroDivisors R) (FractionRing R) K
  let e : Spec (.of K) ≅ Spec (.of (FractionRing R)) :=
    Scheme.Spec.mapIso a.toRingEquiv.toCommRingCatIso.op
  have he : e.hom ≫ Spec.algebraMap R (FractionRing R) = Spec.algebraMap R K := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext <| RingHom.ext fun r => a.commutes r)
  have h' : IsPullback i (c ≫ e.hom) p (Spec.algebraMap R (FractionRing R)) :=
    h.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) (by simp) (by simp) (by simp [he])
  rw [← h'.isoPullback_inv_snd]
  infer_instance

section Completion

local notation "O" => AdicCompletion (IsLocalRing.maximalIdeal R) R

variable (A : Type u) [CommRing A] [Algebra R A] [Module.Flat R A] [Algebra.FiniteType R A]
    [Algebra.Smooth (FractionRing R) (FractionRing R ⊗[R] A)]

local notation "B" => O ⊗[R] A
local notation "N" => integralClosure A (FractionRing A)
local instance : Algebra A B := Algebra.TensorProduct.rightAlgebra

/-- In total rings of fractions, the normalization of an affine chart over
the completed DVR is the base change of its normalization. -/
def normalizationTensorDvrCompletionEquiv :
    N ⊗[R] O ≃+* integralClosure B (FractionRing B) := by
  let N₀ := integralClosure A (A ⊗[R] FractionRing R)
  have : IsIntegrallyClosed (A ⊗[R] FractionRing R) :=
    DvrAffineReducedFibre.isIntegrallyClosed_genericFibre R A
  have : Algebra.Smooth (FractionRing O) (FractionRing O ⊗[O] B) :=
    DvrAffineReducedFibre.smooth_genericFibre_baseChange (A := A)
      (FaithfulSMul.algebraMap_injective R O)
  have : IsIntegrallyClosed (B ⊗[O] FractionRing O) :=
    DvrAffineReducedFibre.isIntegrallyClosed_genericFibre O B
  let a := DvrAffineReducedFibre.integralClosureGenericFibreEquivTotalFractions R A
  let e : N ⊗[A] (A ⊗[R] O) ≃ₐ[A] N ⊗[A] B :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : N ≃ₐ[A] N) (Algebra.TensorProduct.commRight R A O)
  let g : B ⊗[A] N ≃ₐ[B] B ⊗[A] N₀ := Algebra.TensorProduct.congr (AlgEquiv.refl) a.symm
  exact (Algebra.TensorProduct.cancelBaseChange R A A N O).symm.toRingEquiv.trans <|
    e.toRingEquiv.trans <| (Algebra.TensorProduct.comm A N B).toRingEquiv.trans <|
    g.toRingEquiv.trans <| (integralClosureDvrCompletionEquiv R A).toRingEquiv.trans
      (DvrAffineReducedFibre.integralClosureGenericFibreEquivTotalFractions O B).toRingEquiv

private theorem isNormalRing_normalization_completedChart :
    IsNormalRing (integralClosure B (FractionRing B)) := by
  have : Algebra.Smooth (FractionRing O) (FractionRing O ⊗[O] B) :=
    DvrAffineReducedFibre.smooth_genericFibre_baseChange (A := A)
      (FaithfulSMul.algebraMap_injective R O)
  have : _root_.IsReduced (FractionRing O ⊗[O] B) :=
    SmoothReducedProof.isReduced_of_smooth_of_domain (FractionRing O) (FractionRing O ⊗[O] B)
  have : _root_.IsReduced B := isReduced_of_injective
    (Algebra.TensorProduct.includeRight : B →ₐ[O] FractionRing O ⊗[O] B)
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective O (FractionRing O)))
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing O B
  exact isNormalRing_integralClosure_fractionRing_of_finite_minimalPrimes
    (minimalPrimes.finite_of_isNoetherianRing B)

end Completion

private def normalizationTensorChart (S : Type u) [CommRing S] [Algebra R S]
    {X : Scheme.{u}} [IsReduced X] (p : X ⟶ Spec (.of R))
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    (V : X.affineOpens) :
    let Z : Over (Spec (.of R)) := Over.mk (V.1.ι ≫ p)
    let D := Γ(Z.left, ⊤)
    letI := (DvrStableNormalization.globalAlgebraMap Z).toAlgebra
    let ν := X.stacksNormalization hX
    (pullback.fst (ν ≫ p) (Spec.algebraMap R S) ⁻¹ᵁ (ν ⁻¹ᵁ V.1)).toScheme ≅
      Spec (.of (integralClosure D (FractionRing D) ⊗[R] S)) := by
  intro Z D ν
  let := (DvrStableNormalization.globalAlgebraMap Z).toAlgebra
  let W := ν ⁻¹ᵁ V.1
  let b := Spec.algebraMap R S
  let q := ν ≫ p
  let t := pullback.fst q b
  let N := integralClosure D (FractionRing D)
  have : IsAffine Z.left := V.2
  let e : W.toScheme ≅ Spec (.of N) :=
    preimageNormalizationIsoSpecIntegralClosure hX V.1 Z.left.isoSpec.symm
  have he : e.hom ≫ Spec.algebraMap D N = (ν ∣_ V.1) ≫ Z.left.isoSpec.hom :=
    preimageNormalizationIsoSpecIntegralClosure_hom_comp hX V.1 Z.left.isoSpec.symm
  have hD : Z.left.isoSpec.hom ≫ Spec.algebraMap R D = Z.hom := by
    change Z.left.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ Z.hom.appTop) = _
    rw [Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality,
      Category.assoc, Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
      Category.comp_id]
  have hN : Spec.algebraMap D N ≫ Spec.algebraMap R D = Spec.algebraMap R N := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  let e' : Over.mk (W.ι ≫ q) ≅ Over.mk (Spec.algebraMap R N) := Over.isoMk e (by
    change e.hom ≫ Spec.algebraMap R N = W.ι ≫ q
    rw [← hN, ← Category.assoc, he, Category.assoc, hD]
    exact morphismRestrict_ι_assoc ν V.1 p)
  exact (pullbackRestrictIsoRestrict t W).symm ≪≫ pullbackSymmetry t W.ι ≪≫
    pullbackRightPullbackFstIso q b W.ι ≪≫
    ((Over.pullback b) ⋙ Over.forget _).mapIso e' ≪≫ pullbackSpecIso R N S

local notation "O" => AdicCompletion (IsLocalRing.maximalIdeal R) R

/-- Over an affine open of the model, the base change of its normalization
to the completed DVR is the spectrum of the normalization of the new chart. -/
def normalizationDvrCompletionChart {X : Scheme.{u}} [IsReduced X] (p : X ⟶ Spec (.of R))
    [Flat p] [LocallyOfFiniteType p] [Smooth (pullback.snd p (Spec.algebraMap R (FractionRing R)))]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    (V : X.affineOpens) :
    let Z : Over (Spec (.of R)) := Over.mk (V.1.ι ≫ p)
    let D := Γ(Z.left, ⊤)
    letI := (DvrStableNormalization.globalAlgebraMap Z).toAlgebra
    let B := O ⊗[R] D
    let ν := X.stacksNormalization hX
    (pullback.fst (ν ≫ p) (Spec.algebraMap R O) ⁻¹ᵁ (ν ⁻¹ᵁ V.1)).toScheme ≅
      Spec (.of (integralClosure B (FractionRing B))) := by
  intro Z D B ν
  let := (DvrStableNormalization.globalAlgebraMap Z).toAlgebra
  obtain ⟨hflat, hft, hsm⟩ := affineOpen_algebra_hypotheses R p V
  exact normalizationTensorChart R O p hX V ≪≫
    Scheme.Spec.mapIso (normalizationTensorDvrCompletionEquiv R D).toCommRingCatIso.symm.op

/-- The normalization stays normal after extending the base DVR to its completion. -/
theorem isNormal_pullback_normalization_dvrCompletion {X : Scheme.{u}} [IsReduced X]
    (p : X ⟶ Spec (.of R)) [Flat p] [LocallyOfFiniteType p]
    [Smooth (pullback.snd p (Spec.algebraMap R (FractionRing R)))]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite) :
    IsNormal (pullback (X.stacksNormalization hX ≫ p) (Spec.algebraMap R O)) := by
  let ν := X.stacksNormalization hX
  let Y := pullback (ν ≫ p) (Spec.algebraMap R O)
  let t : Y ⟶ _ := pullback.fst (ν ≫ p) (Spec.algebraMap R O)
  have h : IsNormal Y ↔ ∃ (I : Type u) (U : I → Y.Opens),
      IsOpenCover U ∧ ∀ i, IsNormal (U i).toScheme := (isNormal_tfae _).out 1 4
  refine h.mpr ⟨X.affineOpens, fun V => t ⁻¹ᵁ (ν ⁻¹ᵁ V.1), IsOpenCover.mk ?_, fun V => ?_⟩
  · refine top_unique fun z _ => ?_
    obtain ⟨U, hU, hz, _⟩ := exists_isAffineOpen_mem_and_subset
      (show ν (t z) ∈ (⊤ : X.Opens) from trivial)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hz⟩
  · let Z : Over (Spec (.of R)) := Over.mk (V.1.ι ≫ p)
    let D := Γ(Z.left, ⊤)
    let := (DvrStableNormalization.globalAlgebraMap Z).toAlgebra
    obtain ⟨hflat, hft, hsm⟩ := affineOpen_algebra_hypotheses R p V
    have := isNormal_spec_of_isNormalRing (isNormalRing_normalization_completedChart R D)
    exact isNormal_of_iso (normalizationDvrCompletionChart R p hX V)

end Langlands.AlgebraicGeometry
