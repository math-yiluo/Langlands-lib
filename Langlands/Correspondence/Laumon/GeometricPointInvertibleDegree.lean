import Langlands.Correspondence.Laumon.GeometricPointInvertible
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LowerShriek

/-!
# Invertible complexes on a separably closed point: exclusion of the shifts

Let `K` be a separably closed field of characteristic `p ≠ ℓ`, and let `P`, `P'` be bounded
constructible `ℚ̄_ℓ`-complexes on `Spec K` with `P ⊗ P' ≅ 𝟙`. By
`exists_iso_shift_tensorUnit_of_tensor_iso`, `P ≅ 𝟙⟦m⟧` and `P' ≅ 𝟙⟦-m⟧`. If both complexes lie
in cohomological degrees `≥ -1` and receive no nonzero morphism from `𝟙⟦1⟧`, then `m = 0`: both
are the regular module placed in degree `0`.

The second part applies this to shifted compactly supported cohomology complexes. Let
`f : U ⟶ Spec K` and `f' : U' ⟶ Spec K` be compactified morphisms and let `N`, `N'` be module
objects on `U` and `U'`. If `Rf_! N⟦1⟧` and `Rf'_! N'⟦1⟧` are bounded constructible, `Rf_! N` and
`Rf'_! N'` receive no nonzero morphism from the regular module in degree `0`, and the tensor
product of the two shifted complexes is the unit, then both are the regular module placed in
degree `0`.

This is the form in which the shifts are excluded for the Gauss line `RΓ_c(𝔾_m ⊗ k̄, K_χ ⊗ Lψ)[1]`
of Laumon 1987, Proposition (1.4.3.2)(i), p. 150: compactly supported cohomology of a sheaf
starts in degree `0`, so the shifted complex lies in degrees `≥ -1`, and a morphism from `𝟙⟦1⟧`
is a class in `H_c⁰`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace AlgebraicGeometry.ProEtale.CondensedRing

section General

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f)

omit [IsCommMonObj Λ] in
/-- The compactly supported derived pushforward of a module object placed in degree `0` lies in
cohomological degrees `≥ 0`. -/
theorem isGE_rightDerivedLowerShriekOfCompactification_singleFunctor
    (N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)) :
    ((rightDerivedLowerShriekOfCompactification Λ c).obj
      ((DerivedCategory.singleFunctor _ 0).obj N)).IsGE 0 := by
  have : ((lowerStar Λ c.g).rightDerivedFunctor.obj
      ((openImmersionLowerShriek Λ c.i ⋙ DerivedCategory.singleFunctor _ 0).obj N)).IsGE 0 :=
    (lowerStar Λ c.g).isGE_rightDerivedFunctor_obj_singleFunctor
      ((openImmersionLowerShriek Λ c.i).obj N)
  exact DerivedCategory.TStructure.t.isGE_of_iso
    ((lowerStar Λ c.g).rightDerivedFunctor.mapIso
      (((openImmersionLowerShriek Λ c.i).mapDerivedCategorySingleFunctor 0).app N).symm) 0

end General

section GeometricPoint

variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Type u} [Field K] [IsSepClosed K]

local notation "PtMod" =>
  CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (CommRingCat.of K))) Ab)
    (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (CommRingCat.of K)))

variable (ℓ K) in
/-- The unit of the derived category of `Mod_{Spec K}`, shifted by `0`, is the regular module
placed in degree `0`: the composite of `𝟙⟦0⟧ ≅ 𝟙` with the identification
`DerivedCategory.singleFunctorObjUnitIso` of the unit of the derived category with the unit of
`Mod_{Spec K}` in degree `0`. -/
def shiftZeroTensorUnitIsoSingleFunctorRegular :
    (shiftFunctor (DerivedCategory PtMod) (0 : ℤ)).obj (𝟙_ (DerivedCategory PtMod)) ≅
      (DerivedCategory.singleFunctor PtMod 0).obj
        (Mod.regular (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (.of K)))) :=
  (shiftFunctorZero (DerivedCategory PtMod) ℤ).app _ ≪≫
    (DerivedCategory.singleFunctorObjUnitIso PtMod).symm

/-- If `P ≅ 𝟙⟦m⟧` lies in cohomological degrees `≥ -1` and every morphism `𝟙⟦1⟧ ⟶ P` is zero,
then `m ≤ 0`. -/
lemma nonpos_of_iso_shift_tensorUnit_of_hom_eq_zero {P : DerivedCategory PtMod} {m : ℤ}
    (e : P ≅ (shiftFunctor (DerivedCategory PtMod) m).obj (𝟙_ (DerivedCategory PtMod)))
    [P.IsGE (-1)]
    (h : ∀ f : (shiftFunctor (DerivedCategory PtMod) (1 : ℤ)).obj
      (𝟙_ (DerivedCategory PtMod)) ⟶ P, f = 0) : m ≤ 0 := by
  have h₁ := le_neg_of_iso_shift_tensorUnit_of_isGE e (-1)
  by_contra hm
  obtain rfl : m = 1 := by lia
  refine not_isZero_shift_tensorUnit ℓ K 1 ?_
  rw [IsZero.iff_id_eq_zero, ← e.inv_hom_id, h e.inv, zero_comp]

variable [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]

/-- **Invertible bounded constructible complexes without classes in degree `-1`.** Let `K` be a
separably closed field of characteristic `p ≠ ℓ`, and let `P`, `P'` be bounded constructible
`ℚ̄_ℓ`-complexes on `Spec K` in cohomological degrees `≥ -1` such that every morphism from
`𝟙⟦1⟧` to `P` or to `P'` is zero. If `P ⊗ P' ≅ 𝟙`, then `P` and `P'` are both isomorphic to the
regular module placed in degree `0`. -/
theorem nonempty_iso_singleFunctor_regular_of_tensor_iso_tensorUnit_of_hom_eq_zero
    {P P' : DerivedCategory PtMod}
    (hP : boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ)
      (Spec (.of K))) P)
    (hP' : boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ)
      (Spec (.of K))) P')
    [P.IsGE (-1)] [P'.IsGE (-1)]
    (h : ∀ f : (shiftFunctor (DerivedCategory PtMod) (1 : ℤ)).obj
      (𝟙_ (DerivedCategory PtMod)) ⟶ P, f = 0)
    (h' : ∀ f : (shiftFunctor (DerivedCategory PtMod) (1 : ℤ)).obj
      (𝟙_ (DerivedCategory PtMod)) ⟶ P', f = 0)
    (e : P ⊗ P' ≅ 𝟙_ (DerivedCategory PtMod)) :
    Nonempty (P ≅ (DerivedCategory.singleFunctor PtMod 0).obj
        (Mod.regular (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (.of K))))) ∧
      Nonempty (P' ≅ (DerivedCategory.singleFunctor PtMod 0).obj
        (Mod.regular (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (.of K))))) := by
  obtain ⟨m, m', hm, ⟨f⟩, ⟨f'⟩⟩ := exists_iso_shift_tensorUnit_of_tensor_iso hP hP'
    (e ≪≫ ((shiftFunctorZero (DerivedCategory PtMod) ℤ).app _).symm)
  have h₁ := nonpos_of_iso_shift_tensorUnit_of_hom_eq_zero f h
  have h₂ := nonpos_of_iso_shift_tensorUnit_of_hom_eq_zero f' h'
  obtain rfl : m = 0 := by lia
  obtain rfl : m' = 0 := by lia
  exact ⟨⟨f ≪≫ shiftZeroTensorUnitIsoSingleFunctorRegular ℓ K⟩,
    ⟨f' ≪≫ shiftZeroTensorUnitIsoSingleFunctorRegular ℓ K⟩⟩

omit [IsSepClosed K] [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)] in
/-- If an object `X` of the derived category of `Mod_{Spec K}` receives no nonzero morphism from
the regular module placed in degree `0`, then `X⟦1⟧` receives no nonzero morphism from `𝟙⟦1⟧`. -/
theorem eq_zero_of_shift_tensorUnit_hom_shift {X : DerivedCategory PtMod}
    (h : ∀ φ : (DerivedCategory.singleFunctor PtMod 0).obj
      (Mod.regular (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (.of K)))) ⟶ X, φ = 0)
    (g : (shiftFunctor (DerivedCategory PtMod) (1 : ℤ)).obj (𝟙_ (DerivedCategory PtMod)) ⟶
      (shiftFunctor (DerivedCategory PtMod) (1 : ℤ)).obj X) : g = 0 := by
  obtain ⟨g, rfl⟩ := (shiftFunctor (DerivedCategory PtMod) (1 : ℤ)).map_surjective g
  have hg : g = 0 :=
    (cancel_epi (DerivedCategory.singleFunctorObjUnitIso PtMod).hom).1
      ((h ((DerivedCategory.singleFunctorObjUnitIso PtMod).hom ≫ g)).trans comp_zero.symm)
  rw [hg, Functor.map_zero]

/-- **Invertible compactly supported cohomology on a separably closed point.** Let `K` be a
separably closed field of characteristic `p ≠ ℓ`, let `c`, `c'` be compactifications of morphisms
`f : U ⟶ Spec K`, `f' : U' ⟶ Spec K` and let `N`, `N'` be module objects on `U`, `U'`. Let `P`,
`P'` be bounded constructible complexes on `Spec K` with `P ≅ Rf_! N⟦1⟧` and `P' ≅ Rf'_! N'⟦1⟧`.
Assume that every morphism from the regular module in degree `0` to `Rf_! N` and to `Rf'_! N'` is
zero. If `P ⊗ P' ≅ 𝟙`, then `P` and `P'` are both isomorphic to the regular module placed in
degree `0`. -/
theorem nonempty_iso_singleFunctor_regular_of_iso_shift_rightDerivedLowerShriek
    {U U' : Scheme.{u}} {f : U ⟶ Spec (.of K)} {f' : U' ⟶ Spec (.of K)}
    (c : Compactification f) (c' : Compactification f')
    (N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) U))
    (N' : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology U') Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) U'))
    {P P' : DerivedCategory PtMod}
    (hP : boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ)
      (Spec (.of K))) P)
    (hP' : boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ)
      (Spec (.of K))) P')
    (a : P ≅ (shiftFunctor (DerivedCategory PtMod) (1 : ℤ)).obj
      ((rightDerivedLowerShriekOfCompactification (Profinite.padicAlgClRingObj ℓ) c).obj
        ((DerivedCategory.singleFunctor _ 0).obj N)))
    (a' : P' ≅ (shiftFunctor (DerivedCategory PtMod) (1 : ℤ)).obj
      ((rightDerivedLowerShriekOfCompactification (Profinite.padicAlgClRingObj ℓ) c').obj
        ((DerivedCategory.singleFunctor _ 0).obj N')))
    (h : ∀ φ : (DerivedCategory.singleFunctor PtMod 0).obj
        (Mod.regular (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (.of K)))) ⟶
      (rightDerivedLowerShriekOfCompactification (Profinite.padicAlgClRingObj ℓ) c).obj
        ((DerivedCategory.singleFunctor _ 0).obj N), φ = 0)
    (h' : ∀ φ : (DerivedCategory.singleFunctor PtMod 0).obj
        (Mod.regular (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (.of K)))) ⟶
      (rightDerivedLowerShriekOfCompactification (Profinite.padicAlgClRingObj ℓ) c').obj
        ((DerivedCategory.singleFunctor _ 0).obj N'), φ = 0)
    (e : P ⊗ P' ≅ 𝟙_ (DerivedCategory PtMod)) :
    Nonempty (P ≅ (DerivedCategory.singleFunctor PtMod 0).obj
        (Mod.regular (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (.of K))))) ∧
      Nonempty (P' ≅ (DerivedCategory.singleFunctor PtMod 0).obj
        (Mod.regular (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (.of K))))) := by
  have := isGE_rightDerivedLowerShriekOfCompactification_singleFunctor
    (Profinite.padicAlgClRingObj ℓ) c N
  have := isGE_rightDerivedLowerShriekOfCompactification_singleFunctor
    (Profinite.padicAlgClRingObj ℓ) c' N'
  have : ((shiftFunctor (DerivedCategory PtMod) (1 : ℤ)).obj
      ((rightDerivedLowerShriekOfCompactification (Profinite.padicAlgClRingObj ℓ) c).obj
        ((DerivedCategory.singleFunctor _ 0).obj N))).IsGE (-1) :=
    DerivedCategory.TStructure.t.isGE_shift _ 0 1 (-1)
  have : ((shiftFunctor (DerivedCategory PtMod) (1 : ℤ)).obj
      ((rightDerivedLowerShriekOfCompactification (Profinite.padicAlgClRingObj ℓ) c').obj
        ((DerivedCategory.singleFunctor _ 0).obj N'))).IsGE (-1) :=
    DerivedCategory.TStructure.t.isGE_shift _ 0 1 (-1)
  have : P.IsGE (-1) := DerivedCategory.TStructure.t.isGE_of_iso a.symm (-1)
  have : P'.IsGE (-1) := DerivedCategory.TStructure.t.isGE_of_iso a'.symm (-1)
  refine nonempty_iso_singleFunctor_regular_of_tensor_iso_tensorUnit_of_hom_eq_zero hP hP'
    (fun g ↦ ?_) (fun g ↦ ?_) e
  · rw [← cancel_mono a.hom, zero_comp]
    exact eq_zero_of_shift_tensorUnit_hom_shift h _
  · rw [← cancel_mono a'.hom, zero_comp]
    exact eq_zero_of_shift_tensorUnit_hom_shift h' _

end GeometricPoint

end AlgebraicGeometry.ProEtale.CondensedRing
