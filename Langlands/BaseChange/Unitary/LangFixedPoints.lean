import Langlands.BaseChange.Unitary.LangFixedPointsStatement
import Langlands.BaseChange.Unitary.LangGeneralLinear
import Langlands.AnthropicFLT.P2M.Sol.S_IsAdicComplete_of_module_finite
import Langlands.CommutativeAlgebra.DvrCompletion
import Langlands.FieldTheory.FiniteFieldLangKernel
import Langlands.Galois.Local.SeparableUnramifiedArithmeticProof
import Langlands.Galois.Local.SeparableUnramifiedProof
import Langlands.GaloisCohomology.Local.Arithmetic.Powers
import Mathlib.FieldTheory.Finite.Extension

/-! # Finite unramified subfields of the completed unramified field -/

noncomputable section

open IsLocalRing Matrix Polynomial ValuativeRel
open scoped IntermediateField
open Langlands.LocalGalois Langlands.LocalGalois.Separable
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

universe u

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local instance : NontriviallyNormedField F := localNormedField F
local instance : IsUltrametricDist F := localNormedField_ultrametric F
local instance : CompleteSpace F := localNormedField_complete F
local instance : Finite (ResidueField (baseIntegers F)) := localResidue_finite F

local notation "Ω" => SeparableClosure F
local notation "𝔸" => extensionIntegers F (SeparableClosure F)
local notation "κ" => ResidueField (baseIntegers F)

private theorem teichAdjoin_le_inertia {m : ℕ} (hm : 0 < m) {ζ : 𝔸}
    (hζ : IsPrimitiveRoot ζ (Nat.card κ ^ m - 1)) :
    F⟮(ζ : Ω)⟯ ≤ inertiaFixedField F := by
  apply IntermediateField.adjoin_le_iff.mpr
  rw [Set.singleton_subset_iff]
  exact mem_inertiaFixedField_of_pow_eq_one F hm ζ hζ.pow_eq_one

private def teichAdjoinInteger (ζ : 𝔸) : extensionIntegers F F⟮(ζ : Ω)⟯ :=
  ⟨⟨ζ, IntermediateField.mem_adjoin_simple_self F (ζ : Ω)⟩, by
    change spectralNorm F F⟮(ζ : Ω)⟯ _ ≤ 1
    rw [spectralNorm.eq_of_tower (L := Ω)]
    exact ζ.property⟩

/-- A primitive Teichmüller root of order `q^m - 1` generates an unramified
extension of degree `m`. -/
private theorem teichAdjoin_finrank {m : ℕ} (hm : 0 < m) {ζ : 𝔸}
    (hζ : IsPrimitiveRoot ζ (Nat.card κ ^ m - 1)) :
    Module.finrank F F⟮(ζ : Ω)⟯ = m := by
  let E := F⟮(ζ : Ω)⟯
  let kE := ResidueField (extensionIntegers F E)
  let r := residue 𝔸 ζ
  have hr : IsPrimitiveRoot r (Nat.card κ ^ m - 1) := isPrimitiveRoot_residue F hm hζ
  have hq : 1 < Nat.card κ := Finite.one_lt_card
  have hqpow : 1 ≤ Nat.card κ ^ m := Nat.one_le_pow _ _ hq.le
  have hroot : r ^ Nat.card κ ^ m = r := calc
    r ^ Nat.card κ ^ m = r ^ (Nat.card κ ^ m - 1 + 1) := by
      rw [Nat.sub_add_cancel hqpow]
    _ = r := by rw [pow_succ, hr.pow_eq_one, one_mul]
  have hmin : minpoly κ r ∣ X ^ Nat.card κ ^ m - X := by
    apply minpoly.dvd κ r
    simp [hroot]
  have hint : IsIntegral F (ζ : Ω) := Algebra.IsIntegral.isIntegral _
  have hupper : Module.finrank F E ≤ m := by
    rw [IntermediateField.adjoin.finrank hint]
    have hirr : Irreducible (minpoly κ r) :=
      minpoly.irreducible (Algebra.IsIntegral.isIntegral r)
    exact (natDegree_minpoly_le F hm hζ).trans
      (Nat.le_of_dvd hm (hirr.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X hmin))
  let : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional hint
  let : Finite kE := finiteIntermediate_residue_finite F E
  have hurd := (finiteUnramifiedMaximality F E).mp (teichAdjoin_le_inertia F hm hζ)
  have hcard : Nat.card kE = Nat.card κ ^ Module.finrank F E := by
    rw [Module.natCard_eq_pow_finrank (K := κ),
      (arithmeticUnramified_iff_residue_finrank F E).mp hurd]
  let z : kE := residue _ (teichAdjoinInteger F ζ)
  let f := residueInclusion F Ω E
  have hf : f z = r := rfl
  have hz : z ≠ 0 := by
    intro h
    apply hr.ne_zero (teichOrder_ne_zero F hm)
    rw [← hf, h, map_zero]
  let : Fintype kE := Fintype.ofFinite kE
  have hzpow := FiniteField.pow_card_sub_one_eq_one z hz
  have hord : Nat.card κ ^ m - 1 ∣ Nat.card kE - 1 := by
    apply hr.dvd_of_pow_eq_one
    rw [← hf, ← map_pow, ← Fintype.card_eq_nat_card, hzpow, map_one]
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt (Finite.one_lt_card (α := kE))) hord
  rw [hcard] at hle
  change Module.finrank F E = m
  refine le_antisymm hupper (le_of_not_gt fun hlt => ?_)
  have hpow := Nat.pow_lt_pow_right hq hlt
  have hple := Nat.add_le_add_right hle 1
  rw [Nat.sub_add_cancel hqpow,
    Nat.sub_add_cancel (Nat.one_le_pow _ _ hq.le)] at hple
  exact (not_le_of_gt hpow) hple

private theorem teichAdjoin_isGalois {m : ℕ} (hm : 0 < m) {ζ : 𝔸}
    (hζ : IsPrimitiveRoot ζ (Nat.card κ ^ m - 1)) : IsGalois F F⟮(ζ : Ω)⟯ := by
  have : Normal F F⟮(ζ : Ω)⟯ := by
    apply IntermediateField.normal_iff_forall_map_le'.mpr
    intro σ
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    apply IntermediateField.adjoin_le_iff.mpr
    rw [Set.singleton_subset_iff]
    apply mem_adjoin_of_pow_eq_one F hm hζ
    rw [← map_pow, coe_pow_eq_one F hζ.pow_eq_one, map_one]
  exact ⟨⟩

private theorem restrict_arithmeticFrobenius (E : IntermediateField F Ω)
    [FiniteDimensional F E] [IsGalois F E] (hE : E ≤ inertiaFixedField F) :
    ∃ τ : E ≃ₐ[F] E,
      (∀ σ : E ≃ₐ[F] E, ∃ r : ℕ, τ ^ r = σ) ∧
      ∀ x : E, (exists_fixedField_arithmeticFrobenius F).choose
        (IntermediateField.inclusion hE x) = IntermediateField.inclusion hE (τ x) := by
  let f := IntermediateField.inclusion hE
  let E' := f.fieldRange
  let e : E ≃ₐ[F] E' := AlgHom.equivFieldRange f
  let : FiniteDimensional F E' := FiniteDimensional.of_injective
    e.symm.toLinearMap e.symm.injective
  let : IsGalois F E' := IsGalois.of_algEquiv e
  let φ := (exists_fixedField_arithmeticFrobenius F).choose
  let restrict : (inertiaFixedField F ≃ₐ[F] inertiaFixedField F) →* (E' ≃ₐ[F] E') :=
    AlgEquiv.restrictNormalHom E'
  let τ := e.symm.autCongr (restrict φ)
  refine ⟨τ, ?_, ?_⟩
  · intro σ
    obtain ⟨σ', hσ'⟩ :=
      (AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := ↥E')
        (inertiaFixedField F)) (e.autCongr σ)
    obtain ⟨n, hn⟩ := (exists_fixedField_arithmeticFrobenius F).choose_spec.1 E'
      (by infer_instance) σ'
    rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv,
      map_zpow, hσ', inv_mul_eq_one] at hn
    have hτz : τ ^ n = σ := by
      change (e.symm.autCongr (restrict φ)) ^ n = σ
      rw [← map_zpow]
      change e.symm.autCongr (AlgEquiv.restrictNormalHom E' φ ^ n) = σ
      rw [← hn]
      exact (e.autCongr).symm_apply_apply σ
    exact mem_powers_iff_mem_zpowers.mpr ⟨n, hτz⟩
  · intro x
    change φ (algebraMap E' (inertiaFixedField F) (e x)) =
      algebraMap E' (inertiaFixedField F) (e (e.symm (restrict φ (e x))))
    rw [e.apply_symm_apply]
    exact (AlgEquiv.restrictNormal_commutes φ E' (e x)).symm

private def toFixedFieldIntegers {E : IntermediateField F Ω} (hE : E ≤ inertiaFixedField F) :
    extensionIntegers F E →+* fixedFieldIntegers F where
  toFun x := ⟨IntermediateField.inclusion hE (x : E), by
    change spectralNorm F Ω (algebraMap E Ω (x : E)) ≤ 1
    rw [← spectralNorm.eq_of_tower (L := Ω)]
    exact x.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def toCompletedIntegers {E : IntermediateField F Ω} (hE : E ≤ inertiaFixedField F) :
    extensionIntegers F E →+* Integers F :=
  (algebraMap (fixedFieldIntegers F) (Integers F)).comp (toFixedFieldIntegers F hE)

private theorem toCompletedIntegers_injective {E : IntermediateField F Ω}
    (hE : E ≤ inertiaFixedField F) : Function.Injective (toCompletedIntegers F hE) := by
  let : IsDiscreteValuationRing (fixedFieldIntegers F) :=
    fixedFieldIntegersIsDVR_of_valuesFromBase F (fixedFieldValuesFromBase F)
  change Function.Injective
    (algebraMap (fixedFieldIntegers F) (Integers F) ∘ toFixedFieldIntegers F hE)
  apply Function.Injective.comp
  · exact AdicCompletion.of_injective _ _
  · intro x y h
    exact Subtype.ext ((IntermediateField.inclusion hE).injective (congrArg Subtype.val h))

private instance toFixedFieldIntegers_isLocalHom {E : IntermediateField F Ω}
    (hE : E ≤ inertiaFixedField F) : IsLocalHom (toFixedFieldIntegers F hE) where
  map_nonunit x h := by
    apply isUnit_of_map_unit (integerInclusion F Ω E) x
    exact h.map (fixedFieldIntegerInclusion F)

private instance toCompletedIntegers_isLocalHom {E : IntermediateField F Ω}
    (hE : E ≤ inertiaFixedField F) : IsLocalHom (toCompletedIntegers F hE) := by
  unfold toCompletedIntegers
  infer_instance

private theorem toCompletedIntegers_base {E : IntermediateField F Ω}
    (hE : E ≤ inertiaFixedField F) (x : baseIntegers F) :
    toCompletedIntegers F hE (algebraMap (baseIntegers F) (extensionIntegers F E) x) =
      algebraMap 𝒪[F] (Integers F) (RingEquiv.subringCongr (localNormedField_integer F) x) := rfl

private theorem fixedPoints_eq_range_of_residue {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [IsDomain S]
    [IsPrecomplete (maximalIdeal R) R] [IsHausdorff (maximalIdeal S) S]
    (i : R →+* S) (ψ : RingAut S) {t : R}
    (hR : maximalIdeal R = Ideal.span {t}) (hS : maximalIdeal S = Ideal.span {i t})
    (ht : i t ≠ 0) (hfix : ∀ a, ψ (i a) = i a)
    (hres : ∀ x, ψ x = x → ∃ a : R, residue S (i a) = residue S x) :
    {x | ψ x = x} = Set.range i := by
  let B := ψ.toRingHom.eqLocus (RingHom.id S)
  let f : R →+* B := i.codRestrict B hfix
  let J := (maximalIdeal R).map f
  have hJ : J = Ideal.span {f t} := by
    change (maximalIdeal R).map f = _
    rw [hR, Ideal.map_span, Set.image_singleton]
  have hmap : J.map B.subtype = maximalIdeal S := by
    rw [hJ, Ideal.map_span, Set.image_singleton, hS]
    rfl
  let : IsHausdorff J B := ⟨fun x hx => by
    apply Subtype.ext
    change (x : S) = 0
    apply IsHausdorff.haus' (I := maximalIdeal S)
    intro n
    have hn := hx n
    rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top] at hn ⊢
    have hi := Ideal.mem_map_of_mem B.subtype hn
    rwa [Ideal.map_pow, hmap] at hi⟩
  have hsurj : Function.Surjective f := by
    apply surjective_of_mk_map_comp_surjective (I := maximalIdeal R) f
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := hres z z.property
    refine ⟨a, Ideal.Quotient.eq.mpr ?_⟩
    have hdiff : i a - z ∈ maximalIdeal S := by
      rw [← residue_eq_zero_iff, map_sub, ha, sub_self]
    rw [hS, Ideal.mem_span_singleton] at hdiff
    obtain ⟨b, hb⟩ := hdiff
    have hbfix : ψ b = b := by
      have h : ψ (i t * b) = i t * b := by
        have hz : ψ (z : S) = z := z.property
        rw [← hb, map_sub, hfix, hz]
      rw [map_mul, hfix] at h
      exact mul_left_cancel₀ ht h
    change f a - z ∈ J
    rw [hJ, Ideal.mem_span_singleton]
    exact ⟨⟨b, hbfix⟩, Subtype.ext hb⟩
  ext x
  refine ⟨fun hx => ?_, fun ⟨a, ha⟩ => ha ▸ hfix a⟩
  obtain ⟨a, ha⟩ := hsurj ⟨x, hx⟩
  exact ⟨a, congrArg Subtype.val ha⟩

local notation "φ" => AlgEquiv.toRingEquiv (arithmeticFrobenius F)

private theorem fixedPoints_base [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)]
    [IsAdicComplete (maximalIdeal (Integers F)) (Integers F)] {π : 𝒪[F]} (hπ : Irreducible π) :
    {x | arithmeticFrobenius F x = x} = Set.range (algebraMap 𝒪[F] (Integers F)) := by
  let : IsAdicComplete (maximalIdeal 𝒪[F]) 𝒪[F] :=
    Langlands.GaloisCohomology.Local.isAdicComplete_integer F
  let i := algebraMap 𝒪[F] (Integers F)
  have hS := maximalIdeal_eq_span_uniformizer F hπ
  have ht := ((IsDiscreteValuationRing.irreducible_iff_uniformizer (i π)).mpr hS).ne_zero
  apply fixedPoints_eq_range_of_residue i φ hπ.maximalIdeal_eq hS ht
    (arithmeticFrobenius F).commutes
  intro x hx
  have hr := residue_arithmeticFrobenius F x
  change arithmeticFrobenius F x = x at hx
  rw [hx] at hr
  let f := ResidueField.map i
  obtain ⟨r, hr'⟩ := (Langlands.FieldTheory.pow_card_eq_self_iff f _).mp hr.symm
  obtain ⟨a, rfl⟩ := residue_surjective r
  exact ⟨a, hr'⟩

private theorem fixedPoints_extension {E : IntermediateField F Ω} [FiniteDimensional F E]
    [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)]
    [IsAdicComplete (maximalIdeal (Integers F)) (Integers F)]
    (hE : E ≤ inertiaFixedField F) (hu : ArithmeticUnramified F E) {m : ℕ}
    (hd : Module.finrank F E = m) (hfix : ∀ a, (φ ^ m) (toCompletedIntegers F hE a) =
      toCompletedIntegers F hE a) {π : 𝒪[F]} (hπ : Irreducible π) :
    {x | (φ ^ m) x = x} = Set.range (toCompletedIntegers F hE) := by
  let e : 𝒪[F] ≃+* baseIntegers F :=
    (RingEquiv.subringCongr (localNormedField_integer F)).symm
  have he : (maximalIdeal 𝒪[F]).map e = maximalIdeal (baseIntegers F) :=
    map_maximalIdeal_of_surjective e.toRingHom e.surjective
  let : IsAdicComplete (maximalIdeal (baseIntegers F)) (baseIntegers F) :=
    he ▸ (IsAdicComplete.congr_ringEquiv (maximalIdeal 𝒪[F]) e).mpr
      (Langlands.GaloisCohomology.Local.isAdicComplete_integer F)
  let : IsAdicComplete (maximalIdeal (extensionIntegers F E)) (extensionIntegers F E) :=
    P2MW.S_IsAdicComplete_of_module_finite.M4cP1X1.isAdicComplete_maximalIdeal_of_module_finite
      (𝒪 := baseIntegers F) (T := extensionIntegers F E)
  let i := toCompletedIntegers F hE
  let t := algebraMap (baseIntegers F) (extensionIntegers F E) (e π)
  have hb : i t = algebraMap 𝒪[F] (Integers F) π := by
    have h := toCompletedIntegers_base F hE (e π)
    change i t = algebraMap 𝒪[F] (Integers F) (e.symm (e π)) at h
    rwa [e.symm_apply_apply] at h
  have hR : maximalIdeal (extensionIntegers F E) = Ideal.span {t} := by
    rw [← hu.1, ← he, hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton,
      Ideal.map_span, Set.image_singleton]
  have hS : maximalIdeal (Integers F) = Ideal.span {i t} :=
    hb ▸ maximalIdeal_eq_span_uniformizer F hπ
  have ht := ((IsDiscreteValuationRing.irreducible_iff_uniformizer (i t)).mpr hS).ne_zero
  apply fixedPoints_eq_range_of_residue i (φ ^ m) hR hS ht hfix
  intro x hx
  have hr := residue_arithmeticFrobenius_pow F m x
  rw [hx] at hr
  have hcard : Nat.card (ResidueField (extensionIntegers F E)) = Nat.card 𝓀[F] ^ m := by
    rw [Module.natCard_eq_pow_finrank (K := κ),
      (arithmeticUnramified_iff_residue_finrank F E).mp hu, hd]
    rw [Nat.card_congr (localResidueEquiv F).toEquiv]
  obtain ⟨r, hr'⟩ := (Langlands.FieldTheory.pow_card_eq_self_iff (ResidueField.map i) _).mp
    (by rw [hcard, ← hr])
  obtain ⟨a, rfl⟩ := residue_surjective r
  exact ⟨a, hr'⟩

private theorem arithmeticFrobenius_toCompletedIntegers {E : IntermediateField F Ω}
    (hE : E ≤ inertiaFixedField F) (τ : E ≃ₐ[F] E)
    (hτ : ∀ x : E, (exists_fixedField_arithmeticFrobenius F).choose
      (IntermediateField.inclusion hE x) = IntermediateField.inclusion hE (τ x))
    (a : extensionIntegers F E) :
    φ (toCompletedIntegers F hE a) =
      toCompletedIntegers F hE (Langlands.LocalGalois.integerAut F E τ a) := by
  unfold toCompletedIntegers
  change integerAut F (exists_fixedField_arithmeticFrobenius F).choose
    (algebraMap _ _ (toFixedFieldIntegers F hE a)) = _
  rw [integerAut_algebraMap]
  apply congrArg (algebraMap (fixedFieldIntegers F) (Integers F))
  exact Subtype.ext (hτ a)

private theorem fractionFrobenius_pow_algebraMap (m : ℕ) (x : Integers F) :
    (fractionArithmeticFrobenius F ^ m) (algebraMap (Integers F) _ x) =
      algebraMap (Integers F) _ ((φ ^ m) x) := by
  change ((IsFractionRing.ringEquivOfRingEquivHom (Integers F) (FractionRing (Integers F))
    φ) ^ m) (algebraMap (Integers F) _ x) = _
  rw [← map_pow]
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

set_option maxHeartbeats 600000 in
private theorem fixedFractions_eq_range {E : IntermediateField F Ω}
    [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)]
    (i : extensionIntegers F E →+* Integers F) (j : E →+* FractionRing (Integers F)) (m : ℕ)
    (hji : ∀ a : extensionIntegers F E, j (a : E) = algebraMap (Integers F) _ (i a))
    (hi : {x | (φ ^ m) x = x} = Set.range i)
    (hj : ∀ a : E, (fractionArithmeticFrobenius F ^ m) (j a) = j a)
    {t : extensionIntegers F E} (ht : Irreducible (i t)) :
    {x | (fractionArithmeticFrobenius F ^ m) x = x} = Set.range j := by
  ext x
  refine ⟨fun hx => ?_, fun ⟨a, ha⟩ => ha ▸ hj a⟩
  by_cases hx0 : x = 0
  · exact ⟨0, (map_zero j).trans hx0.symm⟩
  let l := algebraMap (Integers F) (FractionRing (Integers F))
  have hl := IsFractionRing.injective (Integers F) (FractionRing (Integers F))
  have htl : l (i t) ≠ 0 := fun h => ht.ne_zero (hl (h.trans (map_zero l).symm))
  have htfix : i t ∈ {x | (φ ^ m) x = x} := by
    rw [hi]
    exact Set.mem_range_self t
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible ht hx0
  have hxu : x = l (u : Integers F) * l (i t) ^ n := by
    simpa [Algebra.smul_def, Units.smul_def, l] using hu
  have hufix : (u : Integers F) ∈ {x | (φ ^ m) x = x} := by
    change (φ ^ m) (u : Integers F) = u
    apply hl
    apply mul_right_cancel₀ (zpow_ne_zero n htl)
    change (fractionArithmeticFrobenius F ^ m) x = x at hx
    have hψ (y : Integers F) : (fractionArithmeticFrobenius F ^ m) (l y) =
        l ((φ ^ m) y) := fractionFrobenius_pow_algebraMap F m y
    have ht' : (φ ^ m) (i t) = i t := htfix
    rw [hxu, map_mul, map_zpow₀, hψ, hψ, ht'] at hx
    exact hx
  obtain ⟨a, ha⟩ : (u : Integers F) ∈ Set.range i := hi ▸ hufix
  refine ⟨(a : E) * (t : E) ^ n, ?_⟩
  rw [map_mul, map_zpow₀, hji, hji, ha, hxu]

private theorem fixedGeneralLinear_eq_range {I K L : Type*} [Fintype I] [DecidableEq I]
    [CommRing K] [CommRing L] (j : K →+* L) (hj : Function.Injective j) (ψ : RingAut L)
    (h : {x | ψ x = x} = Set.range j) :
    {g : GL I L | GeneralLinearGroup.map ψ.toRingHom g = g} =
      Set.range (GeneralLinearGroup.map j) := by
  have hEntry (g : GL I L) (hg : GeneralLinearGroup.map ψ.toRingHom g = g) (p q : I) :
      g p q ∈ Set.range j := by
    rw [← h]
    exact congrArg (fun a : GL I L => a p q) hg
  ext g
  constructor
  · intro hg
    change Matrix.GeneralLinearGroup.map ψ.toRingHom g = g at hg
    have hgi : Matrix.GeneralLinearGroup.map ψ.toRingHom g⁻¹ = g⁻¹ := by
      rw [map_inv, hg]
    choose u hu using hEntry g hg
    choose v hv using hEntry g⁻¹ hgi
    let U : Matrix I I K := u
    let V : Matrix I I K := v
    let jM : Matrix I I K →+* Matrix I I L := RingHom.mapMatrix j
    have hjM : Function.Injective jM := by
      intro a b hab
      ext p q
      exact hj (congrArg (fun c : Matrix I I L => c p q) hab)
    have huM : jM U = g.val := Matrix.ext hu
    have hvM : jM V = g.inv := Matrix.ext hv
    have huv : U * V = 1 := hjM (by rw [map_mul, huM, hvM, g.val_inv, map_one])
    have hvu : V * U = 1 := hjM (by rw [map_mul, huM, hvM, g.inv_val, map_one])
    exact ⟨⟨U, V, huv, hvu⟩, Units.ext huM⟩
  · rintro ⟨a, rfl⟩
    apply Units.ext
    ext p q
    change ψ (j (a.val p q)) = j (a.val p q)
    have hmem : j (a.val p q) ∈ {x | ψ x = x} := by
      rw [h]
      exact Set.mem_range_self (a.val p q)
    exact hmem

set_option maxHeartbeats 600000 in
/-- The fixed objects of a positive power of arithmetic Frobenius arise from the
finite unramified extension of the corresponding degree. -/
theorem fixedPoints_arithmeticFrobenius_pow : FixedPointsArithmeticFrobeniusPowStatement.{u} := by
  intro F _ _ _ _
  let : IsDiscreteValuationRing (fixedFieldIntegers F) :=
    fixedFieldIntegersIsDVR_of_valuesFromBase F (fixedFieldValuesFromBase F)
  let hDvr := Langlands.CommutativeAlgebra.DvrCompletion.isDomain_and_isDiscreteValuationRing
    (fixedFieldIntegers F)
  let : IsDomain (Integers F) := hDvr.1
  let : IsDiscreteValuationRing (Integers F) := hDvr.2
  let : IsAdicComplete (maximalIdeal (Integers F)) (Integers F) := integers_isAdicComplete F
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  refine ⟨inferInstance, inferInstance, inferInstance, fixedPoints_base F hπ, ?_⟩
  intro m hm
  obtain ⟨ζ, hζ⟩ := exists_teich F hm
  let E := F⟮(ζ : SeparableClosure F)⟯
  let : FiniteDimensional F E :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (ζ : SeparableClosure F))
  have hd : Module.finrank F E = m := teichAdjoin_finrank F hm hζ
  let : IsGalois F E := teichAdjoin_isGalois F hm hζ
  have hE : E ≤ inertiaFixedField F := teichAdjoin_le_inertia F hm hζ
  have hu : ArithmeticUnramified F E := (finiteUnramifiedMaximality F E).mp hE
  obtain ⟨τ, hgen, hτ⟩ := restrict_arithmeticFrobenius F E hE
  have horder : orderOf τ = m := by
    rw [orderOf_eq_card_of_forall_mem_powers hgen, IsGalois.card_aut_eq_finrank F E, hd]
  have hτm : τ ^ m = 1 := horder ▸ pow_orderOf_eq_one τ
  let i := toCompletedIntegers F hE
  have hi := toCompletedIntegers_injective F hE
  let K := FractionRing (Integers F)
  let l := algebraMap (Integers F) K
  let j : E →+* K := IsFractionRing.map hi
  have hji (a : extensionIntegers F E) : j a.val = l (i a) :=
    IsLocalization.map_eq (g := i) _ a
  let ψ := fractionArithmeticFrobenius F
  have hψ (x : E) : ψ (j x) = j (τ x) := by
    have heq : ψ.toRingHom.comp j = j.comp τ.toRingHom := by
      apply IsFractionRing.ringHom_ext (A := extensionIntegers F E)
      intro a
      change ψ (j a.val) = j (τ a.val)
      change ψ (j a.val) = j (Langlands.LocalGalois.integerAut F E τ a).val
      rw [hji, hji, ← arithmeticFrobenius_toCompletedIntegers F hE τ hτ a]
      simpa only [pow_one] using fractionFrobenius_pow_algebraMap F 1 (i a)
    exact DFunLike.congr_fun heq x
  have hpow (r : ℕ) (x : E) : (ψ ^ r) (j x) = j ((τ ^ r) x) := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ', pow_succ', RingAut.mul_apply, AlgEquiv.mul_apply, ih, hψ]
  have hjfix (x : E) : (ψ ^ m) (j x) = j x := by rw [hpow, hτm, AlgEquiv.one_apply]
  let φF := (arithmeticFrobenius F).toRingEquiv
  have hifix (a : extensionIntegers F E) : (φF ^ m) (i a) = i a := by
    apply IsFractionRing.injective (Integers F) K
    change l ((φF ^ m) (i a)) = l (i a)
    rw [← fractionFrobenius_pow_algebraMap F, ← hji]
    exact hjfix a.val
  have hInt := fixedPoints_extension F hE hu hd hifix hπ
  let e := RingEquiv.subringCongr (localNormedField_integer F)
  let t := algebraMap (baseIntegers F) (extensionIntegers F E) (e.symm π)
  have ht : Irreducible (i t) := by
    have hb : i t = algebraMap 𝒪[F] (Integers F) π := by
      change toCompletedIntegers F hE
        (algebraMap (baseIntegers F) (extensionIntegers F E) (e.symm π)) = _
      rw [toCompletedIntegers_base F, e.apply_symm_apply]
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, hb]
    exact maximalIdeal_eq_span_uniformizer F hπ
  have hFrac := fixedFractions_eq_range F i j m hji hInt hjfix ht
  exact ⟨E, i, j, τ, hu, hd, inferInstance, hi, j.injective, hgen,
    toCompletedIntegers_base F hE, hji, hψ, hInt, hFrac,
    fun _ => fixedGeneralLinear_eq_range j j.injective (ψ ^ m) hFrac⟩

end Langlands.BaseChange.Unitary
