import Langlands.AbelianScheme.RegularModel.NumericalDataStatement
import Langlands.AbelianScheme.RegularModel.PointedRegularFibre
import Langlands.AlgebraicGeometry.GenericPointAvoidance
import Langlands.AlgebraicGeometry.Picard.CartierIdealStalks
import Langlands.AlgebraicGeometry.ReducedSubscheme
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
import Mathlib.RingTheory.Flat.Localization
import WeilConjectures.AlgebraicGeometry.GlobalSectionsProper

/-! # The multiplicity-one component of a pointed model -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace IsLocalRing

namespace Langlands.AbelianScheme

private theorem flat_fromSpecStalk {Y : Scheme.{u}} (y : Y) : Flat (Y.fromSpecStalk y) := by
  obtain ⟨U, hU, hy, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y) (by trivial)
  let g := Y.presheaf.germ U y hy
  let : Algebra Γ(Y, U) (Y.presheaf.stalk y) := g.hom.toAlgebra
  let : IsLocalization (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl (Y.presheaf.stalk y) :=
    hU.isLocalization_stalk ⟨y, hy⟩
  let : Flat (Spec.map g) := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat _ (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl)
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hy, IsAffineOpen.fromSpecStalk]
  exact inferInstanceAs (Flat (Spec.map g ≫ hU.fromSpec))

open Langlands.AlgebraicGeometry in
private theorem fromSpecStalk_genericPoint_eq_of_generic_specializes {Y : Scheme.{u}}
    (y η : Y) [IsDomain (Y.presheaf.stalk y)] (hgen : η ∈ genericPoints Y) (hsp : η ⤳ y) :
    Y.fromSpecStalk y (genericPoint (Spec (Y.presheaf.stalk y))) = η := by
  let f := Y.fromSpecStalk y
  obtain ⟨a, ha⟩ : η ∈ Set.range f := by
    rw [Scheme.range_fromSpecStalk]
    exact hsp
  exact (GenericPointAvoidance.mem_genericPoints_iff.mp hgen) _
    (ha ▸ (genericPoint_specializes a).map f.continuous)

open Langlands.AlgebraicGeometry in
private theorem isField_stalk_of_generic_specializes_to_domain {Y : Scheme.{u}}
    (y η : Y) [IsDomain (Y.presheaf.stalk y)] (hgen : η ∈ genericPoints Y) (hsp : η ⤳ y) :
    IsField (Y.presheaf.stalk η) := by
  let f := Y.fromSpecStalk y
  let T := Spec (Y.presheaf.stalk y)
  let ξ := genericPoint T
  have hη : f ξ = η := fromSpecStalk_genericPoint_eq_of_generic_specializes y η hgen hsp
  let : Flat f := flat_fromSpecStalk y
  let g := f.stalkMap ξ
  have hginj : Function.Injective g := by
    let : Algebra (Y.presheaf.stalk (f ξ)) (T.presheaf.stalk ξ) := g.hom.toAlgebra
    have : Module.FaithfullyFlat (Y.presheaf.stalk (f ξ)) (T.presheaf.stalk ξ) :=
      @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
        (Flat.stalkMap f ξ) (f.toLRSHom.prop ξ)
    exact (show g.hom.FaithfullyFlat from this).injective
  let : IsIso g := (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hginj, f.stalkMap_surjective ξ⟩
  rw [← hη]
  exact (asIso g).commRingCatIsoToRingEquiv.isField
    (Field.toIsField T.functionField)

private theorem finrank_globalSections_eq_one_of_integral_of_point
    {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (p : Y ⟶ Spec (.of k)) [IsProper p]
    (r : Spec (.of k) ⟶ Y) (hr : r ≫ p = 𝟙 _) :
    let : Algebra k Γ(Y, ⊤) := p.ΓAlgebra
    Module.finrank k Γ(Y, ⊤) = 1 := by
  let : Y.Over (Spec (.of k)) := ⟨p⟩
  let : IsProper (Y ↘ Spec (.of k)) := inferInstanceAs (IsProper p)
  let : Algebra k Γ(Y, ⊤) := p.ΓAlgebra
  let A := Γ(Y, ⊤)
  let α : CommRingCat.of k ⟶ A := (Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop
  let β : A ⟶ CommRingCat.of k := r.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom
  have hcomp : α ≫ β = 𝟙 _ := by
    calc
      α ≫ β = (Scheme.ΓSpecIso (.of k)).inv ≫ (r ≫ p).appTop ≫ (Scheme.ΓSpecIso (.of k)).hom := by
        simp only [α, β, Scheme.Hom.comp_appTop, Category.assoc]
      _ = _ := by simp [hr]
  let : Field A := (Scheme.isField_globalSections_of_universallyClosed (k := k) (X := Y)).toField
  have hinj : Function.Injective β := β.hom.injective
  have hleft (a : k) : β (algebraMap k A a) = a := by
    change (α ≫ β) a = a
    exact congrArg (fun q : CommRingCat.of k ⟶ CommRingCat.of k ↦ q a) hcomp
  let e := AlgEquiv.ofBijective (Algebra.ofId k A) ⟨(algebraMap k A).injective,
    fun b ↦ ⟨β b, hinj (hleft (β b))⟩⟩
  change Module.finrank k A = 1
  simpa using e.toLinearEquiv.finrank_eq.symm

open Langlands.AlgebraicGeometry in
/-- The regular rational point of the closed fibre lies on a component whose
generic local ring has length one and whose global functions have degree one.
The component also has a regular local ring at this point. -/
theorem exists_regular_rationalPoint_multiplicity_one_component
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {C X : Scheme.{u}} (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X)
    (hmodel : IsRegularProperModel c x i)
    (hpoint : ∃ t : Spec (.of K) ⟶ C, t ≫ c = 𝟙 _) :
    ∃ s : ModelComponentIndex x,
      modelComponentMultiplicity x s = 1 ∧ modelComponentConstantDegree x s = 1 ∧
        ∃ t : Spec (.of (ResidueField R)) ⟶ modelComponent x s,
          t ≫ modelComponentHom x s = 𝟙 _ ∧
          IsRegularLocalRing ((modelComponent x s).presheaf.stalk (t (closedPoint (ResidueField R)))) := by
  let : IsProper x := hmodel.2.1
  obtain ⟨r, hr, hreg⟩ := exists_regular_rationalPoint_modelClosedFibre c x i hmodel hpoint
  let Y := modelClosedFibre x
  let y := r (closedPoint (ResidueField R))
  let : IsRegularLocalRing (Y.presheaf.stalk y) := hreg
  obtain ⟨Z, hZ, hy⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible {y} isIrreducible_singleton
  let s : ModelComponentIndex x := ⟨Z, hZ⟩
  let Zc : Closeds Y := ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩
  let η := hZ.1.genericPoint
  have hη : IsGenericPoint η Z := hZ.1.isGenericPoint_genericPoint Zc.2
  have hgen : η ∈ genericPoints Y := by
    change closure ({η} : Set Y) ∈ irreducibleComponents Y
    rw [hη.def]
    exact hZ
  have hsp : η ⤳ y := hη.specializes (hy (Set.mem_singleton y))
  have hfield := isField_stalk_of_generic_specializes_to_domain y η hgen hsp
  have hm : modelComponentMultiplicity x s = 1 := by
    change Module.length (Y.presheaf.stalk η) (Y.presheaf.stalk η) = 1
    let : Field (Y.presheaf.stalk η) := hfield.toField
    exact Module.length_eq_one _ _
  let Zs := (Scheme.IdealSheafData.vanishingIdeal Zc).subscheme
  let j := (Scheme.IdealSheafData.vanishingIdeal Zc).subschemeι
  have range_j : Set.range j = Z := ReducedSubscheme.range_subschemeι_vanishingIdeal Zc
  let : IsReduced Zs := ReducedSubscheme.isReduced_vanishingIdeal_subscheme Zc
  let : IrreducibleSpace Zs :=
    j.isEmbedding.toHomeomorph.irreducibleSpace_iff.mpr (Subtype.irreducibleSpace (range_j.symm ▸ hZ.1))
  let : IsIntegral (modelComponent x s) := isIntegral_of_irreducibleSpace_of_isReduced Zs
  obtain ⟨t, ht⟩ := ReducedSubscheme.exists_lift_vanishingIdeal r Zc (by
    rintro z ⟨a, rfl⟩
    have ha : a = closedPoint (ResidueField R) := Subsingleton.elim _ _
    rw [ha]
    exact hy (Set.mem_singleton y))
  have hp : t ≫ modelComponentHom x s = 𝟙 _ := by
    calc
      t ≫ modelComponentHom x s = (t ≫ j) ≫ modelClosedFibreHom x :=
        (Category.assoc t j (modelClosedFibreHom x)).symm
      _ = 𝟙 _ := (congrArg (· ≫ modelClosedFibreHom x) ht).trans hr
  refine ⟨s, hm, finrank_globalSections_eq_one_of_integral_of_point (modelComponentHom x s) t hp, t, hp, ?_⟩
  let z := t (closedPoint (ResidueField R))
  have hz : j z = y := congrArg (fun f : Spec (.of (ResidueField R)) ⟶ Y ↦ f (closedPoint (ResidueField R))) ht
  let : IsRegularLocalRing (Y.presheaf.stalk (j z)) := hz.symm ▸ hreg
  let w := genericPoint (Spec (Y.presheaf.stalk (j z)))
  have hη' : Y.fromSpecStalk (j z) w = η :=
    fromSpecStalk_genericPoint_eq_of_generic_specializes (j z) η hgen (hz.symm ▸ hsp)
  open Langlands.AlgebraicGeometry.Picard.CartierIdealStalks in
  have hbot : stalkIdeal j.ker (j z) = ⊥ := by
    apply bot_unique
    have hmem : Y.fromSpecStalk (j z) w ∈ j.ker.support := by
      rw [hη', Scheme.IdealSheafData.ker_subschemeι]
      change η ∈ ((Scheme.IdealSheafData.vanishingIdeal Zc).support : Set Y)
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact hη.mem
    simpa only [w, genericPoint_eq_bot_of_affine, PrimeSpectrum.asIdeal_bot] using
      (stalkIdeal_le_iff j.ker (j z) w).mpr hmem
  obtain ⟨U, hU, hzU, _⟩ := exists_isAffineOpen_mem_and_subset (show j z ∈ (⊤ : Y.Opens) from trivial)
  have hker : RingHom.ker (j.stalkMap z).hom = ⊥ := by
    rw [j.ker_stalkMap ⟨U, hU⟩ z hzU,
      ← Langlands.AlgebraicGeometry.Picard.CartierIdealStalks.stalkIdeal_eq j.ker (j z) ⟨U, hU⟩ hzU, hbot]
  let : IsIso (j.stalkMap z) := (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨(RingHom.injective_iff_ker_eq_bot _).mpr hker, j.stalkMap_surjective z⟩
  exact IsRegularLocalRing.of_ringEquiv (asIso (j.stalkMap z)).commRingCatIsoToRingEquiv

/-- A pointed model has a component of multiplicity one and constant-field
degree one. -/
theorem exists_multiplicity_one_component_of_point
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {C X : Scheme.{u}} (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X)
    (hmodel : IsRegularProperModel c x i)
    (hpoint : ∃ t : Spec (.of K) ⟶ C, t ≫ c = 𝟙 _) :
    ∃ s : ModelComponentIndex x,
      modelComponentMultiplicity x s = 1 ∧ modelComponentConstantDegree x s = 1 := by
  obtain ⟨s, hm, hw, _⟩ := exists_regular_rationalPoint_multiplicity_one_component c x i hmodel hpoint
  exact ⟨s, hm, hw⟩

end Langlands.AbelianScheme
