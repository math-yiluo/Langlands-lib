import Langlands.Correspondence.Laumon.FourierFiniteCycles
import Langlands.Correspondence.Laumon.ConstantExtensionTrait
import Langlands.Correspondence.Laumon.NearbyStalkInertia
import Langlands.Correspondence.Laumon.StrictTargetTraitStrictlyHenselian
import Mathlib.Algebra.Polynomial.Taylor

/-!
# The geometric generic point of a finite Fourier target

The strict identity chart is the strict trait, and its geometric generic fibre is the
spectrum of the separable generic closure. Its map to the Fourier target takes the point
to the generic point of the affine line.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial

namespace Langlands.Henniart.Laumon

section IdentityChart

variable (κ : Type u) [Field κ]

local notation "ι" => endStrictRingHom κ
local notation "f₀" => 𝟙 (Spec (CommRingCat.of (endRing κ)))

/-- The chart over the identity morphism of the end trait is the strict target trait. -/
def finiteFourierTargetChartIso : strictChart ι f₀ ≅ endStrictTrait κ :=
  asIso (pullback.snd f₀ (Spec.map (CommRingCat.ofHom ι)))

/-- The geometric generic fibre of the identity chart is the geometric generic point. -/
def finiteFourierTargetGenericFibreIso :
    traitNearbyGeneric ι f₀ ≅ Spec (.of (endGenericClosure κ)) := by
  have : IsIso (strictChartStructure ι f₀) := (finiteFourierTargetChartIso κ).isIso_hom
  have : IsIso (strictChartGenericPoint ι f₀) :=
    inferInstanceAs (IsIso (pullback.snd (strictChartStructure ι f₀) (strictTraitGenericPoint κ)))
  exact asIso (pullback.snd (strictChartGenericPoint ι f₀) _)

/-- The special point of the identity chart maps to the special point of the strict trait. -/
theorem finiteFourierTargetPoint_comp_chartIso :
    (finiteFourierTargetPoint κ ≫ (traitNearbyModel ι f₀).i) ≫
        (finiteFourierTargetChartIso κ).hom =
      strictTraitSpecialPoint κ := by
  change (_ ≫ pullback.fst _ _) ≫ pullback.snd _ _ = _
  simp only [Category.assoc, finiteFourierTargetPoint, rationalStrictChartPoint,
    pullback.lift_fst_assoc, pullback.lift_snd]

/-- The geometric generic fibre inclusion of the identity chart is the geometric generic
point of the strict trait under the two comparisons. -/
theorem finiteFourierTargetGenericFibreIso_comp :
    (traitNearbyModel ι f₀).ε ≫ (finiteFourierTargetChartIso κ).hom =
      (finiteFourierTargetGenericFibreIso κ).hom ≫ fourierStrictGenericPoint κ := by
  let g := strictChartStructure ι f₀
  let j := strictTraitGenericPoint κ
  let p := strictChartGenericPoint ι f₀
  let i := Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField κ) (endGenericClosure κ)))
  change (pullback.fst p i ≫ pullback.fst g j) ≫ g =
    pullback.snd p i ≫ Spec.map (CommRingCat.ofHom (strictGenericHom κ))
  rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc]
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

/-- The residue morphism of the strict trait sends its geometric special point to the closed
point of the trait. -/
theorem strictTraitSpecialPoint_closedPoint :
    letI := (isField_strictResidueRing (k := κ)).toField
    (strictTraitSpecialPoint κ).base (IsLocalRing.closedPoint (strictResidueRing κ)) =
      IsLocalRing.closedPoint (endStrictRing κ) := by
  let := (isField_strictResidueRing (k := κ)).toField
  apply PrimeSpectrum.ext
  change Ideal.comap (strictResidue κ) (IsLocalRing.maximalIdeal (strictResidueRing κ)) =
    IsLocalRing.maximalIdeal (endStrictRing κ)
  have hbot : IsLocalRing.maximalIdeal (strictResidueRing κ) = ⊥ :=
    @IsLocalRing.maximalIdeal_eq_bot (strictResidueRing κ)
      (isField_strictResidueRing (k := κ)).toField
  exact (congrArg (Ideal.comap (strictResidue κ)) hbot).trans
    (Ideal.mk_ker.trans (maximalIdeal_endStrictRing κ).symm)

end IdentityChart

section Target

variable (k : Type u) [Field k] {κ : Type u} [Field κ] [Algebra k κ] (a : κ)

/-- The geometric generic point of the finite target trait, mapped to the affine Fourier target. -/
abbrev finiteFourierTargetGenericPoint : Spec (.of (endGenericClosure κ)) ⟶ (fourierLine k).left :=
  fourierStrictGenericPoint κ ≫ fourierStrictTargetMap (finiteFourierTargetTrait k κ a)

/-- Evaluation at `a + t` gives an embedding of the polynomial coordinate ring of the
Fourier target into the end ring. -/
theorem finiteFourierTargetEval_injective :
    Function.Injective (Polynomial.eval₂RingHom ((endConstantHom κ).comp (algebraMap k κ))
      (endConstantHom κ a + endUniformizer κ .dualZero)) := by
  let ρ := Polynomial.eval₂RingHom ((endConstantHom κ).comp (algebraMap k κ))
    (endConstantHom κ a + endUniformizer κ .dualZero)
  let ψ := endChartCoordinate κ .dualZero
  let τ := (Polynomial.taylorEquiv a).toRingEquiv.toRingHom
  let φ := Polynomial.mapRingHom (algebraMap k κ)
  have he : ρ = ψ.comp (τ.comp φ) := by
    apply Polynomial.ringHom_ext
    · intro c
      have hτ (b : κ) : τ (C b) = C b := Polynomial.taylor_C a b
      simp [ρ, ψ, φ, endChartCoordinate, hτ]
    · have hτ : τ X = X + C a := Polynomial.taylor_X a
      simp [ρ, ψ, φ, endChartCoordinate, hτ, eval₂_add, add_comm]
  have hψ : Function.Injective ψ := by
    intro p q hpq
    apply Polynomial.coe_injective κ
    exact (endPowerSeriesHom_endChartCoordinate κ .dualZero p).symm.trans
      ((congrArg (endPowerSeriesHom κ) hpq).trans
        (endPowerSeriesHom_endChartCoordinate κ .dualZero q))
  change Function.Injective ρ
  rw [he]
  exact hψ.comp ((Polynomial.taylor_injective a).comp
    (Polynomial.map_injective (algebraMap k κ) (algebraMap k κ).injective))

end Target

/-- The geometric generic point of the finite target trait lies over the generic point of
the affine Fourier target. -/
abbrev FiniteFourierTargetGenericPointStatement : Prop :=
  ∀ (k : Type u) [Field k] {κ : Type u} [Field κ] [Algebra k κ] (a : κ),
    (finiteFourierTargetGenericPoint k a).base (IsLocalRing.closedPoint (endGenericClosure κ)) =
      genericPoint (fourierLine k).left

set_option backward.isDefEq.respectTransparency false in
theorem finiteFourierTargetGenericPoint_base : FiniteFourierTargetGenericPointStatement.{u} := by
  intro k hk κ hκ hAlg a
  let ρ := Polynomial.eval₂RingHom ((endConstantHom κ).comp (algebraMap k κ))
    (endConstantHom κ a + endUniformizer κ .dualZero)
  let φ := (strictGenericHom κ).comp ((endStrictRingHom κ).comp ρ)
  have hEnd : Function.Injective ((strictGenericHom κ).comp (endStrictRingHom κ)) := by
    intro r s h
    change strictGenericHom κ (endStrictRingHom κ r) = strictGenericHom κ (endStrictRingHom κ s) at h
    rw [strictGenericHom_endStrictRingHom, strictGenericHom_endStrictRingHom] at h
    exact Subtype.ext ((algebraMap (endField κ) (endGenericClosure κ)).injective h)
  have hφ : Function.Injective φ := hEnd.comp (finiteFourierTargetEval_injective k a)
  let x := IsLocalRing.closedPoint (endGenericClosure κ)
  have hgen : (Spec.map (CommRingCat.ofHom φ)).base x = genericPoint (Spec (.of k[X])) := by
    rw [genericPoint_eq_bot_of_affine]
    apply PrimeSpectrum.ext
    change Ideal.comap φ x.asIdeal = ⊥
    rw [Ideal.eq_bot_of_prime x.asIdeal]
    exact Ideal.comap_bot_of_injective φ hφ
  let e := (affineLine.isoSpecPolynomial k).inv
  have h : finiteFourierTargetGenericPoint k a = Spec.map (CommRingCat.ofHom φ) ≫ e := by
    change Spec.map (CommRingCat.ofHom (strictGenericHom κ)) ≫
        Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) ≫
          Spec.map (CommRingCat.ofHom ρ) ≫ e = _
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← Spec.map_comp_assoc,
      ← CommRingCat.ofHom_comp]
    rfl
  exact (congrArg (fun f : Spec (.of (endGenericClosure κ)) ⟶ (fourierLine k).left ↦ f.base x) h).trans
    ((congrArg e.base hgen).trans (genericPoint_eq_of_isOpenImmersion e))

end Langlands.Henniart.Laumon
