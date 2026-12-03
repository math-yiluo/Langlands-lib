import Langlands.Correspondence.Laumon.PointStalkCoefficientChange
import Langlands.Correspondence.Laumon.DerivedCompleteSectionsFinite
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.IntegralReductionTriangleNatural
import WeilConjectures.CategoryTheory.RingObjects.Condensed.ContinuousMapGlobalSections

/-!
# The kernel of the reduction of stalk cohomology modulo `ℓⁿ`

For the reduction `𝒪_E ⟶ 𝒪_E ⧸ ℓⁿ` and an isomorphism `c : T C₀ ≅ C`, the reduction map on stalk
cohomology `Hᵐ(C₀)_x ⟶ Hᵐ(C)_x` (`coefficientChangeStalk`) has kernel `ℓⁿ Hᵐ(C₀)_x`. This follows
from the distinguished triangle `M --ℓⁿ--> M ⟶ res(T M) ⟶` on the point
(`AlgebraicGeometry.ProEtale.integersModPowReduction_distinguished`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable {k : Type u} [Field k]

section General

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
  {F : Type u} [CommRing F]
  {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- If `c` is invertible, the change of coefficients `v ↦ ε ≫ T(v) ≫ d_x ≫ Lx^*(c)` vanishes
only where `T(v)` vanishes. -/
theorem map_eq_zero_of_coefficientChangeHom_eq_zero (n : ℤ)
    {C₀ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f)))}
    {C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ' (strictChartSpecial ι f)))}
    (c : (Mod.extendScalars (coefficientMap a (strictChartSpecial ι f))).leftDerivedFunctor.obj C₀ ⟶
      C) [IsIso c]
    (x : Spec (.of F) ⟶ strictChartSpecial ι f)
    (v : L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).obj (specZUnitShift Λ n) ⟶ L((x)^*⟦Λ⟧).obj C₀)
    (hv : coefficientChangeHom a f n c x v = 0) :
    (Mod.extendScalars (coefficientMap a (Spec (.of F)))).leftDerivedFunctor.map v = 0 := by
  have h : pointUnitShiftExtendScalars a n ≫
      (Mod.extendScalars (coefficientMap a (Spec (.of F)))).leftDerivedFunctor.map v ≫
        (derivedUpperStarExtendScalarsIso a x).hom.app C₀ ≫ L((x)^*⟦Λ'⟧).map c = 0 := hv
  rw [← cancel_epi (pointUnitShiftExtendScalars a n), comp_zero,
    ← cancel_mono ((derivedUpperStarExtendScalarsIso a x).hom.app C₀ ≫ L((x)^*⟦Λ'⟧).map c),
    zero_comp, Category.assoc]
  exact h

end General

section Reduction

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [Algebra E (PadicAlgCl ℓ)] {N : ℕ}

section Symmetric

attribute [local instance] isCommMonObj_condensedRingObj_symmetric

/-- A morphism into a complex of `𝒪_E`-modules killed by the reduction modulo `ℓᴺ` is a multiple
of `ℓᴺ`. -/
theorem exists_eq_zsmul_of_integersModPowReduction_map_eq_zero {Y : Scheme.{u}}
    {B P : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) Y))} (v : B ⟶ P)
    (hv : (Mod.extendScalars (integersModPowReduction Y ℓ E N)).leftDerivedFunctor.map v = 0) :
    ∃ z : B ⟶ P, v = ((ℓ : ℤ) ^ N) • z := by
  let adj := Mod.derivedExtendMapDerivedCategoryAdjunction (integersModPowReduction Y ℓ E N)
  have h : v ≫ adj.unit.app P = 0 := by
    have hn : v ≫ adj.unit.app P = adj.unit.app B ≫
        (Mod.comap (integersModPowReduction Y ℓ E N)).mapDerivedCategory.map
          ((Mod.extendScalars (integersModPowReduction Y ℓ E N)).leftDerivedFunctor.map v) :=
      adj.unit.naturality v
    rw [hn, hv]
    exact (congrArg (adj.unit.app B ≫ ·)
      ((Mod.comap (integersModPowReduction Y ℓ E N)).mapDerivedCategory.map_zero _ _)).trans comp_zero
  exact exists_eq_zsmul_of_comp_eq_zero ((ℓ : ℤ) ^ N) (adj.unit.app P) _
    (integersModPowReduction_distinguished ℓ E N P) v h _ rfl

end Symmetric

/-- `ℓᴺ` vanishes in the global sections of `(𝒪_E ⧸ ℓᴺ)̲`. -/
theorem intCast_pow_eq_zero_Γ_integersModPowRingObj :
    (((ℓ : ℤ) ^ N : ℤ) : MonObj.Γ (Profinite.integersModPowRingObj.{u} ℓ E N)) = 0 := by
  have h : (((ℓ : ℤ) ^ N : ℤ) : PadicAlgCl.integersModPow ℓ E N) = 0 := by
    rw [Int.cast_pow, Int.cast_natCast]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [← map_intCast (Profinite.continuousMapConstRingHom.{u} (PadicAlgCl.integersModPow ℓ E N)), h,
    map_zero]

variable {F : Type u} [CommRing F]
  {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- **The kernel of the reduction.** For the reduction `𝒪_E ⟶ 𝒪_E ⧸ ℓᴺ` and an isomorphism
`c : T C₀ ≅ C`, the reduction map on stalk cohomology vanishes exactly on the multiples of `ℓᴺ`. -/
theorem coefficientChangeStalk_integersModPow_eq_zero_iff (m : ℤ)
    {C₀ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) (strictChartSpecial ι f)))}
    {C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj (Profinite.integersModPowRingObj ℓ E N) (strictChartSpecial ι f)))}
    (c : (Mod.extendScalars (coefficientMap (Profinite.padicIntegersRingObjToIntegersModPow ℓ E N)
      (strictChartSpecial ι f))).leftDerivedFunctor.obj C₀ ⟶ C) [IsIso c]
    (x : Spec (.of F) ⟶ strictChartSpecial ι f)
    (y : pointStalkCohomology (Profinite.padicIntegersRingObj ℓ E) f C₀ x m) :
    coefficientChangeStalk (Profinite.padicIntegersRingObjToIntegersModPow ℓ E N) f m c x y = 0 ↔
      ∃ z, y = ((ℓ : ℤ) ^ N) • z := by
  let Θ := pointSectionsHomEquiv (Profinite.padicIntegersRingObj ℓ E) m (L((x)^*⟦_⟧).obj C₀)
  let Θ' := pointSectionsHomEquiv (Profinite.integersModPowRingObj ℓ E N) m (L((x)^*⟦_⟧).obj C)
  constructor
  · intro hy
    have h₁ : coefficientChangeHom (Profinite.padicIntegersRingObjToIntegersModPow ℓ E N) f m c x
        (Θ y) = 0 :=
      (pointSectionsHomEquiv_coefficientChangeStalk _ f m c x y).symm.trans
        ((congrArg Θ' hy).trans (map_zero Θ'))
    have h₂ := map_eq_zero_of_coefficientChangeHom_eq_zero _ f m c x _ h₁
    obtain ⟨z, hz⟩ := exists_eq_zsmul_of_integersModPowReduction_map_eq_zero _ h₂
    refine ⟨Θ.symm z, Θ.injective ?_⟩
    exact (hz.trans (congrArg (((ℓ : ℤ) ^ N) • ·) (Θ.apply_symm_apply z).symm)).trans
      (map_zsmul Θ _ _).symm
  · rintro ⟨z, hz⟩
    subst hz
    refine (map_zsmul _ _ _).trans ?_
    refine (Int.cast_smul_eq_zsmul (MonObj.Γ (Profinite.integersModPowRingObj.{u} ℓ E N)) _ _).symm.trans ?_
    exact (congrArg (fun r : MonObj.Γ (Profinite.integersModPowRingObj.{u} ℓ E N) ↦
        r • coefficientChangeStalk (Profinite.padicIntegersRingObjToIntegersModPow ℓ E N) f m c x z)
        intCast_pow_eq_zero_Γ_integersModPowRingObj).trans
      (zero_smul (MonObj.Γ (Profinite.integersModPowRingObj.{u} ℓ E N))
        (coefficientChangeStalk (Profinite.padicIntegersRingObjToIntegersModPow ℓ E N) f m c x z))

end Reduction

end Langlands.Henniart.Laumon
