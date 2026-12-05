import Langlands.AbelianScheme.RegularModel.ModelComponentGeometry
import Langlands.AlgebraicGeometry.Picard.CartierIdealStalks
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.OrderOfVanishing.Basic
import WeilConjectures.AlgebraicGeometry.EffectiveCartierSum
import WeilConjectures.AlgebraicGeometry.Modules.ZeroLocus
import WeilConjectures.AlgebraicGeometry.StalkNonzerodivisorCartierSpreading
import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Affine

/-! # The vertical effective Cartier divisors of a regular model -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry TopologicalSpace IsLocalRing
open scoped BigOperators AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard
open CartierIdealStalks PrimeDivisor
open Scheme.IdealSheafData

/-- Decreasing the coefficients of a product of divisor ideals enlarges the
ideal. In particular every partial sum of the closed fibre defines a closed
subscheme of that fibre. -/
theorem prod_pow_idealSheaf_le_of_ge {X : Scheme.{u}} {V : Type*} [Fintype V]
    (J : V → X.IdealSheafData) {n m : V → ℕ} (hnm : n ≤ m) :
    (∏ j, (J j) ^ m j) ≤ ∏ j, (J j) ^ n j := by
  have hm : m = n + (m - n) := by
    funext j
    exact (Nat.add_sub_of_le (hnm j)).symm
  calc
    (∏ j, (J j) ^ m j) = (∏ j, (J j) ^ n j) * (∏ j, (J j) ^ (m - n) j) := by
      conv_lhs => rw [hm]
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    _ ≤ _ := Scheme.IdealSheafData.mul_le_left' _ _

/-- The closed subscheme of an ideal containing the kernel of a closed
immersion factors through its source. -/
def subschemeToClosedImmersion {Y X : Scheme.{u}} (f : Y ⟶ X) [IsClosedImmersion f]
    {J : X.IdealSheafData} (h : f.ker ≤ J) : J.subscheme ⟶ Y :=
  inclusion h ≫ inv f.toImage

@[reassoc]
theorem subschemeToClosedImmersion_comp {Y X : Scheme.{u}} (f : Y ⟶ X)
    [IsClosedImmersion f] {J : X.IdealSheafData} (h : f.ker ≤ J) :
    subschemeToClosedImmersion f h ≫ f = J.subschemeι := by
  have he : inv f.toImage ≫ f = f.imageι := by
    rw [← cancel_epi f.toImage, IsIso.hom_inv_id_assoc, Scheme.Hom.toImage_imageι]
  rw [subschemeToClosedImmersion, Category.assoc, he]
  exact inclusion_subschemeι h

instance {Y X : Scheme.{u}} (f : Y ⟶ X) [IsClosedImmersion f]
    {J : X.IdealSheafData} (h : f.ker ≤ J) : IsClosedImmersion (subschemeToClosedImmersion f h) := by
  let : IsClosedImmersion (subschemeToClosedImmersion f h ≫ f) := by
    rw [subschemeToClosedImmersion_comp]
    infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion _ f

private theorem isEffectiveCartierIdeal_of_isInvertible {X : Scheme.{u}}
    {J : X.IdealSheafData} (hJ : J.IsInvertible) : IsEffectiveCartierIdeal J := by
  apply LocalEquationCartier.isEffectiveCartierIdeal_of_local
  intro z
  obtain ⟨U, hz, a, ha, heq⟩ := hJ z
  exact ⟨U, hz, a, heq, (isSMulRegular_iff_right_eq_zero_of_smul).mpr
    fun _ h ↦ (mul_left_mem_nonZeroDivisors_eq_zero_iff ha).mp h⟩

private def stalkIdealHom {X : Scheme.{u}} (z : X) :
    X.IdealSheafData →* Ideal (X.presheaf.stalk z) where
  toFun J := stalkIdeal J z
  map_one' := by
    obtain ⟨U, hU, hz, _⟩ := exists_isAffineOpen_mem_and_subset (show z ∈ (⊤ : X.Opens) from trivial)
    rw [stalkIdeal_eq _ z ⟨U, hU⟩ hz, one_eq_top, ideal_top, Pi.top_apply, Ideal.map_top]
    exact Ideal.one_eq_top.symm
  map_mul' J L := by
    obtain ⟨U, hU, hz, _⟩ := exists_isAffineOpen_mem_and_subset (show z ∈ (⊤ : X.Opens) from trivial)
    rw [stalkIdeal_eq _ z ⟨U, hU⟩ hz, stalkIdeal_eq J z ⟨U, hU⟩ hz,
      stalkIdeal_eq L z ⟨U, hU⟩ hz, ideal_mul, Pi.mul_apply, Ideal.map_mul]

private theorem stalkIdealHom_apply {X : Scheme.{u}} (z : X) (J : X.IdealSheafData) :
    stalkIdealHom z J = stalkIdeal J z := rfl

private theorem stalkIdeal_radical {X : Scheme.{u}} (J : X.IdealSheafData) (z : X) :
    stalkIdeal J.radical z = (stalkIdeal J z).radical := by
  obtain ⟨U, hU, hz, _⟩ := exists_isAffineOpen_mem_and_subset (show z ∈ (⊤ : X.Opens) from trivial)
  let V : X.affineOpens := ⟨U, hU⟩
  let : Algebra Γ(X, U) (X.presheaf.stalk z) :=
    X.presheaf.algebra_section_stalk ⟨z, hz⟩
  let p := (V.2.primeIdealOf ⟨z, hz⟩).asIdeal
  let : IsLocalization.AtPrime (X.presheaf.stalk z) p := V.2.isLocalization_stalk ⟨z, hz⟩
  rw [stalkIdeal_eq J.radical z V hz, radical_ideal, stalkIdeal_eq J z V hz]
  exact IsLocalization.map_radical p.primeCompl (X.presheaf.stalk z) (J.ideal V)

private theorem isInvertible_radical_of_isRegular
    {X : Scheme.{u}} [IsRegular X] [IsIntegral X] [IsLocallyNoetherian X]
    {J : X.IdealSheafData} (hJ : J.IsInvertible) : J.radical.IsInvertible := by
  have h := isInvertible_ker_of_stalk_nonzerodivisor J.radical.subschemeι (fun z ↦ by
    obtain ⟨U, hU, hz, _⟩ := exists_isAffineOpen_mem_and_subset (show z ∈ (⊤ : X.Opens) from trivial)
    let A := X.presheaf.stalk z
    let : UniqueFactorizationMonoid A := IsRegular.uniqueFactorizationMonoid_stalk (X := X) z
    let : StrongNormalizationMonoid A := UniqueFactorizationMonoid.strongNormalizationMonoid
    obtain ⟨a, ha, heq⟩ := stalkIdeal_eq_span (isEffectiveCartierIdeal_of_isInvertible hJ) z
    let b := UniqueFactorizationMonoid.radical a
    refine ⟨⟨U, hU⟩, hz, b, ?_,
      fun _ _ hab ↦ mul_left_cancel₀ UniqueFactorizationMonoid.radical_ne_zero hab⟩
    rw [ker_subschemeι, ← stalkIdeal_eq J.radical z ⟨U, hU⟩ hz, stalkIdeal_radical, heq]
    exact Ideal.radical_span_singleton_eq_span_radical ha)
  simpa only [ker_subschemeι] using h

private abbrev modelComponentVerticalIdeal
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (x : X ⟶ Spec (.of R)) (s : ModelComponentIndex x) : X.IdealSheafData :=
  (modelComponentι x s).ker

private abbrev modelComponentGenericPoint
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (x : X ⟶ Spec (.of R)) (s : ModelComponentIndex x) : X :=
  modelClosedFibreι x s.2.1.genericPoint

section Components

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
  (x : X ⟶ Spec (.of R))

local notation "Y" => modelClosedFibre x
local notation "ι" => modelClosedFibreι x
local notation "I" => modelComponentVerticalIdeal x
local notation "η" => modelComponentGenericPoint x

private theorem modelComponent_support_eq (s : ModelComponentIndex x) :
    ((I s).support : Set X) = ι '' s.1 := by
  let : IsClosedImmersion ι := isClosedImmersion_modelClosedFibreι x
  let : IsClosedImmersion (modelComponentι x s) := inferInstanceAs
    (IsClosedImmersion ((modelComponentIdeal x s).subschemeι ≫ ι))
  rw [Scheme.Hom.support_ker, (modelComponentι x s).isClosedMap.isClosed_range.closure_eq,
    range_modelComponentι]

/-- The ideal of a component is supported in the special fibre. -/
theorem modelComponent_support_le_closedFibre (s : ModelComponentIndex x) :
    (I s).support ≤ (ι).ker.support := by
  have h := Scheme.Hom.range_subset_ker_support ι
  change ((I s).support : Set X) ⊆ (ι).ker.support
  rw [modelComponent_support_eq]
  exact fun _ ⟨y, _, hy⟩ ↦ h ⟨y, hy⟩

private theorem stalkIdeal_component_ne [IsIntegral X] {s t : ModelComponentIndex x}
    (hst : t ≠ s) : stalkIdeal (I t) (η s) = ⊤ := by
  let : IsClosedImmersion ι := isClosedImmersion_modelClosedFibreι x
  have hs := s.2.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents s.1 s.2)
  apply stalkIdeal_eq_top_of_not_mem
  intro h
  change η s ∈ ((I t).support : Set X) at h
  rw [modelComponent_support_eq] at h
  obtain ⟨y, hy, heq⟩ := h
  have he : y = s.2.1.genericPoint := (ι).isEmbedding.injective heq
  have hle : s.1 ⊆ t.1 :=
    (hs.mem_closed_set_iff (isClosed_of_mem_irreducibleComponents t.1 t.2)).mp (he ▸ hy)
  exact hst (Subtype.ext (Set.Subset.antisymm (s.2.2 t.2.1 hle) hle))

private theorem stalkIdeal_ne_bot_of_isInvertible [IsIntegral X]
    {J : X.IdealSheafData} (hJ : J.IsInvertible) (z : X) : stalkIdeal J z ≠ ⊥ := by
  obtain ⟨a, ha, haJ⟩ := stalkIdeal_eq_span (isEffectiveCartierIdeal_of_isInvertible hJ) z
  rw [haJ, ne_eq, Ideal.span_singleton_eq_bot]
  exact ha

private theorem stalkIdeal_component_self [IsIntegral X] (s : ModelComponentIndex x)
    [IsDiscreteValuationRing (X.presheaf.stalk (η s))]
    (hI : (I s).IsInvertible) : stalkIdeal (I s) (η s) = maximalIdeal _ := by
  have hp : (stalkIdeal (I s) (η s)).IsPrime := by
    obtain ⟨U, hU, hz, _⟩ := exists_isAffineOpen_mem_and_subset
      (show η s ∈ (⊤ : X.Opens) from trivial)
    show (stalkIdeal (modelComponentι x s).ker (η s)).IsPrime
    rw [ker_modelComponentι_eq_closureIdeal, stalkIdeal_eq _ _ ⟨U, hU⟩ hz]
    exact closureIdeal_stalk_isPrime (η s) (η s) specializes_rfl ⟨U, hU⟩ hz
  exact IsLocalRing.eq_maximalIdeal (hp.isMaximal (stalkIdeal_ne_bot_of_isInvertible hI _))

private theorem stalkIdeal_component_product [IsIntegral X] [Fintype (ModelComponentIndex x)]
    (s : ModelComponentIndex x) [IsDiscreteValuationRing (X.presheaf.stalk (η s))]
    (hI : (I s).IsInvertible) (n : ModelComponentIndex x → ℕ) :
    stalkIdeal (∏ t, (I t) ^ n t) (η s) = (maximalIdeal _) ^ n s := by
  classical
  change stalkIdealHom (η s) (∏ t, (I t) ^ n t) = _
  simp only [map_prod, map_pow]
  rw [Finset.prod_eq_single_of_mem s (Finset.mem_univ _)]
  · exact congrArg (· ^ n s) (stalkIdeal_component_self x s hI)
  · intro t _ hts
    rw [stalkIdealHom_apply, stalkIdeal_component_ne x hts, ← Ideal.one_eq_top]
    exact one_pow _

/-- Every closed-fibre component has finite indexing type for a proper model. -/
theorem finite_modelComponentIndex [IsProper x] : Finite (ModelComponentIndex x) := by
  let k := ResidueField R
  let : (Y).Over (Spec (.of k)) := ⟨modelClosedFibreHom x⟩
  let : IsProper (Y ↘ Spec (.of k)) := inferInstanceAs (IsProper (modelClosedFibreHom x))
  let : IsNoetherian Y := Scheme.Modules.isNoetherian_of_isProper k (X := Y)
  exact NoetherianSpace.finite_irreducibleComponents.to_subtype

end Components

section Regular

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {X : Scheme.{u}} (x : X ⟶ Spec (.of R))

local notation "Y" => modelClosedFibre x
local notation "ι" => modelClosedFibreι x
local notation "I" => modelComponentVerticalIdeal x
local notation "η" => modelComponentGenericPoint x

private theorem exists_componentGenericPoint_of_coheight_one [Flat x] [LocallyOfFiniteType x]
    (z : X) (hz : Order.coheight z = 1) (hY : z ∈ (ι).ker.support) :
    ∃ s : ModelComponentIndex x, η s = z := by
  let : IsClosedImmersion ι := isClosedImmersion_modelClosedFibreι x
  change z ∈ ((ι).ker.support : Set X) at hY
  rw [Scheme.Hom.support_ker, (ι).isClosedMap.isClosed_range.closure_eq] at hY
  obtain ⟨y, rfl⟩ := hY
  let s : ModelComponentIndex x := ⟨irreducibleComponent y, irreducibleComponent_mem_irreducibleComponents y⟩
  refine ⟨s, ?_⟩
  have hs := s.2.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents s.1 s.2)
  have hy : ι y ≤ η s := (hs.specializes (show y ∈ s.1 from mem_irreducibleComponent)).map (ι).continuous
  by_contra hne
  have hlt : ι y < η s := by
    refine lt_of_le_not_ge hy fun h ↦ hne ?_
    exact ((show η s ⤳ ι y from hy).antisymm (show ι y ⤳ η s from h)).eq
  have hge := Order.coheight_add_one_le hlt
  rw [coheight_modelComponentGenericPoint x s, hz] at hge
  exact (by decide : ¬ (1 : ℕ∞) + 1 ≤ 1) hge

private theorem dvr_stalk_of_coheight_one [IsRegular X] (z : X)
    (hz : Order.coheight z = 1) : IsDiscreteValuationRing (X.presheaf.stalk z) := by
  let : IsRegularLocalRing (X.presheaf.stalk z) := IsRegular.isRegularLocalRing_stalk (X := X) z
  exact IsRegularLocalRing.isDiscreteValuationRing _ (by rw [ringKrullDim_stalk_eq_coheight, hz]; rfl)

/-- An effective Cartier ideal supported in the special fibre factors as a
product of powers of the component ideals. The equality is checked at the
height-one points in the regular scheme. -/
theorem exists_eq_prod_modelComponentIdeals
    [IsRegular X] [IsIntegral X] [IsProper x] [Flat x] [Fintype (ModelComponentIndex x)]
    (hI : ∀ s, (I s).IsInvertible) (J : X.IdealSheafData) (hJ : J.IsInvertible)
    (hJs : J.support ≤ (ι).ker.support) :
    ∃ n : ModelComponentIndex x → ℕ, J = ∏ s, (I s) ^ n s := by
  classical
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian x
  have hloc (s : ModelComponentIndex x) :
      ∃ n : ℕ, stalkIdeal J (η s) = (maximalIdeal _) ^ n := by
    let : IsDiscreteValuationRing (X.presheaf.stalk (η s)) :=
      dvr_stalk_of_coheight_one (η s) (coheight_modelComponentGenericPoint x s)
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk (η s))
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
      (stalkIdeal_ne_bot_of_isInvertible hJ (η s)) hπ
    exact ⟨n, by rw [hn, hπ.maximalIdeal_eq, Ideal.span_singleton_pow]⟩
  choose n hn using hloc
  refine ⟨n, ?_⟩
  have hprod : (∏ s, (I s) ^ n s).IsInvertible := Finset.prod_induction _
    (fun J : X.IdealSheafData ↦ J.IsInvertible) (fun _ _ ha hb ↦ ha.mul hb)
    isInvertible_top fun s _ ↦ (hI s).pow (n s)
  apply eq_of_stalkIdeal_eq_coheight_one (IsRegular.uniqueFactorizationMonoid_stalk (X := X))
    (isEffectiveCartierIdeal_of_isInvertible hJ) (isEffectiveCartierIdeal_of_isInvertible hprod)
  intro z hz
  let : IsDiscreteValuationRing (X.presheaf.stalk z) := dvr_stalk_of_coheight_one z hz
  by_cases hy : z ∈ (ι).ker.support
  · obtain ⟨s, rfl⟩ := exists_componentGenericPoint_of_coheight_one x z hz hy
    exact (hn s).trans (stalkIdeal_component_product x s (hI s) n).symm
  · have hJz := stalkIdeal_eq_top_of_not_mem J (fun h ↦ hy (hJs h))
    have hIz (s : ModelComponentIndex x) : stalkIdealHom z (I s) = 1 := by
      rw [stalkIdealHom_apply, Ideal.one_eq_top]
      exact stalkIdeal_eq_top_of_not_mem (I s)
        (fun h ↦ hy (modelComponent_support_le_closedFibre x s h))
    rw [hJz, ← Ideal.one_eq_top, ← stalkIdealHom_apply, map_prod]
    simp only [map_pow, hIz, one_pow, Finset.prod_const_one]

private theorem length_stalk_closedFibre {y : Y} :
    Module.length ((Y).presheaf.stalk y) ((Y).presheaf.stalk y) =
      Module.length (X.presheaf.stalk (ι y))
        (X.presheaf.stalk (ι y) ⧸ stalkIdeal (ι).ker (ι y)) := by
  let : IsClosedImmersion ι := isClosedImmersion_modelClosedFibreι x
  let A := X.presheaf.stalk (ι y)
  let B := (Y).presheaf.stalk y
  let f : A →+* B := ((ι).stalkMap y).hom
  have hf : Function.Surjective f := (ι).stalkMap_surjective y
  let : Algebra A B := f.toAlgebra
  have hker : RingHom.ker f = stalkIdeal (ι).ker (ι y) := by
    obtain ⟨U, hU, hz, _⟩ := exists_isAffineOpen_mem_and_subset (show ι y ∈ (⊤ : X.Opens) from trivial)
    rw [stalkIdeal_eq _ _ ⟨U, hU⟩ hz]
    exact (ι).ker_stalkMap ⟨U, hU⟩ y hz
  let e := RingHom.quotientKerEquivOfSurjective hf
  let E : (A ⧸ RingHom.ker f) ≃ₗ[A] B :=
    { e.toAddEquiv with
      map_smul' := fun a b ↦ by
        change e (Ideal.Quotient.mk _ a * b) = f a * e b
        rw [map_mul, RingHom.quotientKerEquivOfSurjective_apply_mk] }
  rw [← hker, E.length_eq, Module.length_eq_of_surjective (show Function.Surjective (algebraMap A B) from hf)]

private theorem modelComponentMultiplicity_eq_exponent
    [IsRegular X] [IsIntegral X] [IsProper x] [Flat x] [Fintype (ModelComponentIndex x)]
    (hI : ∀ s, (I s).IsInvertible) (n : ModelComponentIndex x → ℕ)
    (hn : (ι).ker = ∏ s, (I s) ^ n s) (s : ModelComponentIndex x) :
    modelComponentMultiplicity x s = (n s : ℕ∞) := by
  let A := X.presheaf.stalk (η s)
  let : IsDiscreteValuationRing A :=
    dvr_stalk_of_coheight_one (η s) (coheight_modelComponentGenericPoint x s)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hJ : stalkIdeal (ι).ker (η s) = Ideal.span {π ^ n s} := by
    rw [hn, stalkIdeal_component_product x s (hI s) n, hπ.maximalIdeal_eq,
      Ideal.span_singleton_pow]
  change Module.length _ _ = _
  rw [length_stalk_closedFibre x, hJ, ← Ring.ord, Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero hπ.ne_zero),
    Ring.ord_of_irreducible hπ]
  simp

end Regular

section Models

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {C X : Scheme.{u}}
  (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X)
  (hc : IsSmoothProperCurve c) (hmodel : IsRegularProperModel c x i)

local notation "Y" => modelClosedFibre x
local notation "ι" => modelClosedFibreι x

/-- The ideal of the closed fibre is generated by the image of a uniformizer. -/
theorem ker_modelClosedFibre_eq_uniformizer {π : R} (hπ : Irreducible π) :
    (ι).ker = ofIdealTop (Ideal.span {((Scheme.ΓSpecIso (.of R)).inv ≫ x.appTop) π}) := by
  let k := ResidueField R
  let b := Spec.algebraMap R k
  let f := CommRingCat.ofHom (residue R)
  let e := (Scheme.ΓSpecIso (.of R)).inv
  let : IsClosedImmersion b := IsClosedImmersion.spec_of_surjective f residue_surjective
  have hbase : b.ker = ofIdealTop ((maximalIdeal R).map e.hom) := by
    rw [Scheme.ker_of_isAffine]
    congr 1
    ext t
    obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso e).surjective t
    have ha : b.appTop (e a) = (Scheme.ΓSpecIso (.of k)).inv (residue R a) := by
      exact congrArg (fun q : CommRingCat.of R ⟶ Γ(Spec (.of k), ⊤) ↦ q a)
        (Scheme.ΓSpecIso_inv_naturality f).symm
    rw [RingHom.mem_ker, ha,
      Ideal.mem_map_iff_of_surjective e.hom (ConcreteCategory.bijective_of_isIso e).surjective]
    constructor
    · intro h
      have h' := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).injective
        (h.trans (map_zero (Scheme.ΓSpecIso (.of k)).inv.hom).symm)
      exact ⟨a, (IsLocalRing.residue_eq_zero_iff a).mp h', rfl⟩
    · rintro ⟨a', ha', haa⟩
      have h' : a' = a := (ConcreteCategory.bijective_of_isIso e).injective haa
      subst a'
      exact (congrArg (Scheme.ΓSpecIso (.of k)).inv
        ((IsLocalRing.residue_eq_zero_iff a).mpr ha')).trans (map_zero _)
  change (pullback.fst x b).ker = _
  rw [ker_fst_of_isClosedImmersion b x, hbase, comap_ofIdealTop, hπ.maximalIdeal_eq,
    Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
  rfl

include hc hmodel in
/-- The special fibre of a regular proper model is a principal effective
Cartier divisor. Its dual ideal sheaf is trivial. -/
theorem modelClosedFibre_principal :
    (ι).ker.IsInvertible ∧ Nonempty ((ι).ker.toModulesᵛ ≅ 𝟙_ X.Modules) := by
  let : IsIntegral X := regularProperModel_isIntegral c x i hc hmodel
  let α := (Scheme.ΓSpecIso (.of R)).inv ≫ x.appTop
  let : IsIso α := regularProperModel_globalSections_isIso c x i hc hmodel
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let u := α π
  have hu : u ≠ 0 := fun h ↦ hπ.ne_zero
    ((ConcreteCategory.bijective_of_isIso α).injective (h.trans (map_zero α.hom).symm))
  let U := Scheme.Modules.unit X
  let φ := U.smulHom u
  have : SheafOfModules.IsInvertible.{u, u, u} U :=
    SheafOfModules.instIsInvertibleUnit.{u, u, u} (R := X.ringCatSheaf)
  have hφ : φ ≠ 0 := by
    intro h
    apply hu
    have h1 : (U.smulHom u).app ⊤ (1 : Γ(X, ⊤)) = u :=
      (Scheme.Modules.smulHom_app_top_apply U u (1 : Γ(X, ⊤))).trans (mul_one u)
    rw [← h1]
    change φ.app ⊤ (1 : Γ(X, ⊤)) = 0
    rw [h]
    rfl
  have heq : φ.zeroLocus = (ι).ker := by
    rw [ker_modelClosedFibre_eq_uniformizer x hπ]
    apply Scheme.IdealSheafData.ext
    funext V
    rw [φ.ideal_zeroLocus V (Scheme.Modules.isFreeGenerator_one V.1)
      (Scheme.Modules.isFreeGenerator_one V.1) (Scheme.Modules.smulHom_app_apply U u V.1 (1 : Γ(X, V.1))),
      ofIdealTop_ideal, Ideal.map_span, Set.image_singleton]
  have hC := Scheme.Modules.Hom.isInvertible_zeroLocus hφ
  obtain ⟨e⟩ := φ.nonempty_iso_dual_toModules_tensorObj hC
  rw [← heq]
  exact ⟨hC, ⟨(e ≪≫ ρ_ _).symm⟩⟩

include hc hmodel in
/-- The special fibre is the sum of its reduced components with coefficients
their generic lengths. All these coefficients are positive finite integers. -/
theorem modelClosedFibre_factorization [Fintype (ModelComponentIndex x)] :
    ∃ n : ModelComponentIndex x → ℕ, (ι).ker = ∏ s, (modelComponentι x s).ker ^ n s ∧
      ∀ s, 0 < n s ∧ modelComponentMultiplicity x s = (n s : ℕ∞) := by
  let : IsRegular X := hmodel.1
  let : IsProper x := hmodel.2.1
  let : Flat x := hmodel.2.2.1
  let : IsIntegral X := regularProperModel_isIntegral c x i hc hmodel
  have hI := isInvertible_modelComponent_ker c x i hc hmodel
  obtain ⟨n, hn⟩ := exists_eq_prod_modelComponentIdeals x hI (ι).ker
    (modelClosedFibre_principal c x i hc hmodel).1 le_rfl
  refine ⟨n, hn, fun s ↦ ⟨?_, modelComponentMultiplicity_eq_exponent x hI n hn s⟩⟩
  have heq := modelComponentMultiplicity_eq_exponent x hI n hn s
  have hp : 0 < modelComponentMultiplicity x s := by
    unfold modelComponentMultiplicity
    exact Module.length_pos
  exact_mod_cast heq ▸ hp

include hc hmodel in
/-- The ideal cutting out the reduction of the special fibre is the product
of the distinct reduced component ideals. -/
theorem modelClosedFibre_reduction_ker [Fintype (ModelComponentIndex x)] :
    ((Y).nilradical.subschemeι ≫ ι).ker = ∏ s : ModelComponentIndex x, (modelComponentι x s).ker := by
  classical
  let : IsProper x := hmodel.2.1
  let : Flat x := hmodel.2.2.1
  let : IsRegular X := hmodel.1
  let : IsIntegral X := regularProperModel_isIntegral c x i hc hmodel
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian x
  let : IsClosedImmersion ι := isClosedImmersion_modelClosedFibreι x
  let J := (ι).ker
  let I (s : ModelComponentIndex x) := (modelComponentι x s).ker
  have hK : ((Y).nilradical.subschemeι ≫ ι).ker = J.radical := by
    rw [Scheme.Hom.ker_comp, ker_subschemeι, ← vanishingIdeal_top, map_vanishingIdeal,
      ← vanishingIdeal_support]
    congr 1
    apply SetLike.coe_injective
    rw [Closeds.coe_closure, Closeds.coe_top, Set.image_univ, Scheme.Hom.support_ker]
  rw [hK]
  have hI := isInvertible_modelComponent_ker c x i hc hmodel
  have hJ := (modelClosedFibre_principal c x i hc hmodel).1
  have hp : (∏ s, I s).IsInvertible := Finset.prod_induction _
    (fun L : X.IdealSheafData ↦ L.IsInvertible) (fun _ _ h₁ h₂ ↦ h₁.mul h₂)
    (one_eq_top ▸ isInvertible_top) fun s _ ↦ hI s
  obtain ⟨n, hn, hlen⟩ := modelClosedFibre_factorization c x i hc hmodel
  apply eq_of_stalkIdeal_eq_coheight_one (IsRegular.uniqueFactorizationMonoid_stalk (X := X))
    (isEffectiveCartierIdeal_of_isInvertible (isInvertible_radical_of_isRegular hJ))
    (isEffectiveCartierIdeal_of_isInvertible hp)
  intro z hz
  by_cases hmem : z ∈ J.support
  · obtain ⟨s, rfl⟩ := exists_componentGenericPoint_of_coheight_one x z hz hmem
    let : IsDiscreteValuationRing (X.presheaf.stalk (modelComponentGenericPoint x s)) :=
      dvr_stalk_of_coheight_one _ hz
    rw [stalkIdeal_radical, hn,
      stalkIdeal_component_product x s (hI s) n, Ideal.radical_pow _ (hlen s).1.ne',
      (IsLocalRing.maximalIdeal.isMaximal _).isPrime.isRadical.radical]
    symm
    simpa only [pow_one] using stalkIdeal_component_product x s (hI s) (fun _ ↦ 1)
  · rw [stalkIdeal_radical, stalkIdeal_eq_top_of_not_mem J hmem, Ideal.radical_top]
    rw [← Ideal.one_eq_top, ← stalkIdealHom_apply, map_prod]
    symm
    apply Finset.prod_eq_one
    intro s _
    rw [stalkIdealHom_apply, Ideal.one_eq_top]
    exact stalkIdeal_eq_top_of_not_mem _
      (fun h ↦ hmem (modelComponent_support_le_closedFibre x _ h))

end Models

end Langlands.AbelianScheme
