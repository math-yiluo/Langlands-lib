import Langlands.AbelianScheme.OrdinaryDoublePointChart
import Langlands.AlgebraicGeometry.TangentSmoothness
import Langlands.AnthropicFLT.Definitions.Def_AlgebraicCurve_CurveModelSmooth
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! # Smoothness at a discrete valuation stalk over an algebraically closed field -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing Polynomial

namespace Langlands.AbelianScheme

universe u

section Algebra

variable (k : Type u) [Field k] [IsAlgClosed k]
variable {B : Type u} [CommRing B] [Algebra k B]

attribute [local instance] Ideal.Quotient.field

private theorem formallySmooth_atPrime_of_dvr_of_domain [IsDomain B] [Algebra.FiniteType k B]
    (m : Ideal B) [m.IsMaximal] [IsDiscreteValuationRing (Localization.AtPrime m)] :
    Algebra.FormallySmooth k (Localization.AtPrime m) := by
  let R := Localization.AtPrime m
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨⟨a, d⟩, ha⟩ := IsLocalization.surj m.primeCompl π
  have hd := IsLocalization.map_units R d
  have hirr : Irreducible (algebraMap B R a) := ha ▸ (irreducible_mul_isUnit hd).mpr hπ
  have hspan := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hirr
  have ham : a ∈ m := (IsLocalization.AtPrime.to_map_mem_maximal_iff R m a).mp
    ((mem_maximalIdeal _).mpr hirr.not_isUnit)
  have ha0 : a ≠ 0 := fun h ↦ hirr.ne_zero (by simp [h])
  have ht := AlgebraicCurve.CurveModel.transcendental_of_mem k
    (show m ≠ ⊤ from Ideal.IsMaximal.ne_top ‹_›) ham ha0
  let e : k[X] →ₐ[k] B := Polynomial.aeval a
  let : Algebra k[X] B := e.toRingHom.toAlgebra
  have hX : algebraMap k[X] B X = a := Polynomial.aeval_X _
  have : IsScalarTower k k[X] B := IsScalarTower.of_algebraMap_eq fun t ↦ (e.commutes t).symm
  have : IsScalarTower k k[X] R := IsScalarTower.of_algebraMap_eq fun t ↦ by
    rw [IsScalarTower.algebraMap_apply k B R, IsScalarTower.algebraMap_apply k[X] B R,
      IsScalarTower.algebraMap_apply k k[X] B]
  have : Module.IsTorsionFree k[X] B :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (transcendental_iff_injective.mp ht)
  have : Module.Flat k[X] B := inferInstance
  have : Algebra.FiniteType k[X] B := .of_restrictScalars_finiteType k _ _
  have : Algebra.FinitePresentation k[X] B := (Algebra.FinitePresentation.of_finiteType).mp ‹_›
  let p := m.under k[X]
  have hpX : X ∈ p := by change algebraMap k[X] B X ∈ m; rwa [hX]
  have : p.IsMaximal := Ideal.IsPrime.isMaximal inferInstance fun h ↦
    Polynomial.X_ne_zero (show (X : k[X]) ∈ (⊥ : Ideal k[X]) from h ▸ hpX)
  let _ := Localization.AtPrime.algebraOfLiesOver p m
  have : Module.Finite k (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  have : Module.Finite (B ⧸ m) m.ResidueField :=
    Module.Finite.of_surjective (Algebra.linearMap _ _)
      (m.bijective_algebraMap_quotient_residueField).2
  have : Module.Finite k m.ResidueField := Module.Finite.trans (B ⧸ m) _
  have : Algebra.IsSeparable k m.ResidueField := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : IsScalarTower k p.ResidueField m.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun t ↦ by
      rw [IsScalarTower.algebraMap_apply k k[X] p.ResidueField,
        IsScalarTower.algebraMap_apply k k[X] m.ResidueField,
        IsScalarTower.algebraMap_apply k[X] p.ResidueField m.ResidueField]
  have : Algebra.IsSeparable p.ResidueField m.ResidueField :=
    Algebra.isSeparable_tower_top_of_isSeparable k p.ResidueField m.ResidueField
  have : Algebra.IsUnramifiedAt k[X] m := by
    rw [Algebra.isUnramifiedAt_iff_map_eq (p := p)]
    refine ⟨inferInstance, le_antisymm ?_ ?_⟩
    · apply Ideal.map_le_iff_le_comap.mpr
      intro f hf
      rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply k[X] B R]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R m _).mpr hf
    · rw [hspan, Ideal.span_singleton_le_iff_mem, ← hX, ← IsScalarTower.algebraMap_apply k[X] B R]
      exact Ideal.mem_map_of_mem _ hpX
  have : Algebra.IsEtaleAt k[X] m := .of_isUnramifiedAt_of_flat m
  exact Algebra.FormallySmooth.comp k k[X] R

/-- A localization of a finite type algebra over an algebraically closed field at a maximal
ideal is formally smooth over that field if the localization is a discrete valuation ring. -/
theorem formallySmooth_of_dvr_localization [Algebra.FiniteType k B]
    (m : Ideal B) [m.IsMaximal] (R : Type*) [CommRing R] [Algebra B R]
    [Algebra k R] [IsScalarTower k B R] [IsLocalization.AtPrime R m]
    [IsDomain R] [IsDiscreteValuationRing R] : Algebra.FormallySmooth k R := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  let K := RingHom.ker (algebraMap B R)
  have hK : K.map (algebraMap B R) ≤ (⊥ : Ideal B).map (algebraMap B R) := by
    rw [Ideal.map_bot, Ideal.map_le_iff_le_comap, ← RingHom.ker_eq_comap_bot]
  obtain ⟨g, hg⟩ := RingTheory.exists_span_singleton_mul_le_of_localization (M := m.primeCompl)
    R K.fg_of_isNoetherianRing hK
  let D := Localization.Away (g : B)
  have hsub : Submonoid.powers (g : B) ≤ m.primeCompl := Submonoid.powers_le.mpr g.2
  let : Algebra D R := IsLocalization.localizationAlgebraOfSubmonoidLe D R _ _ hsub
  have : IsScalarTower B D R := IsLocalization.localization_isScalarTower_of_submonoid_le D R _ _ hsub
  have : IsScalarTower k D R := IsScalarTower.of_algebraMap_eq fun t ↦ by
    rw [IsScalarTower.algebraMap_apply k B R,
      IsScalarTower.algebraMap_apply k B D, ← IsScalarTower.algebraMap_apply B D R]
  have hinj : Function.Injective (algebraMap D R) := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (g : B))]
    simp only [← IsScalarTower.algebraMap_apply B D R]
    intro x y
    constructor
    · exact fun h ↦ by simpa only [← IsScalarTower.algebraMap_apply B D R] using congrArg (algebraMap D R) h
    · intro he
      have hx : x - y ∈ K := by change algebraMap B R (x - y) = 0; rw [map_sub, he, sub_self]
      have hxy : (g : B) * (x - y) = 0 :=
        hg (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hx)
      apply (IsLocalization.Away.algebraMap_isUnit (S := D) (g : B)).mul_left_cancel
      have hm := congrArg (algebraMap B D) hxy
      rw [map_mul, map_sub, mul_sub, map_zero, sub_eq_zero] at hm
      exact hm
  have : IsDomain D := Function.Injective.isDomain (algebraMap D R) hinj
  let n := m.map (algebraMap B D)
  have hdis := (m.disjoint_powers_iff_notMem_of_isPrime (g : B)).mpr g.2
  have : n.IsMaximal := IsLocalization.isMaximal_of_isMaximal_disjoint _ D m hdis
  have he : n.comap (algebraMap B D) = m :=
    IsLocalization.under_map_of_isPrime_disjoint _ D (inferInstance : m.IsPrime) hdis
  have : IsLocalization.AtPrime (Localization.AtPrime n) m := by
    have hloc := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (S := D) (Submonoid.powers (g : B)) (Localization.AtPrime n) n
    have hcompl : (n.comap (algebraMap B D)).primeCompl = m.primeCompl := by
      ext z
      change (z ∉ n.comap (algebraMap B D)) ↔ z ∉ m
      rw [he]
    exact cast (congrArg (fun M : Submonoid B ↦ IsLocalization M (Localization.AtPrime n))
      hcompl) hloc
  let e := IsLocalization.algEquiv m.primeCompl R (Localization.AtPrime n)
  have : IsDomain (Localization.AtPrime n) := Function.Injective.isDomain e.symm e.symm.injective
  have : IsDiscreteValuationRing (Localization.AtPrime n) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  have : Algebra.FiniteType B D := inferInstance
  have : Algebra.FiniteType k D := .trans (inferInstance : Algebra.FiniteType k B) inferInstance
  have hD := formallySmooth_atPrime_of_dvr_of_domain k n
  exact Algebra.FormallySmooth.of_equiv (e.symm.restrictScalars k)

end Algebra

/-- Over an algebraically closed field, a closed point of a locally finite type scheme
with discrete valuation stalk lies in the smooth locus. -/
theorem mem_smoothLocus_of_discreteValuationStalk {k : Type u} [Field k] [IsAlgClosed k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] (y : Y) (hy : IsClosed {y})
    [IsDomain (Y.presheaf.stalk y)] [IsDiscreteValuationRing (Y.presheaf.stalk y)] :
    y ∈ p.smoothLocus := by
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y) (by trivial)
  let B := Γ(Y, V)
  let R := Y.presheaf.stalk y
  let t := Spec.preimage (hV.fromSpec ≫ p)
  let : Algebra k B := t.hom.toAlgebra
  have ht : t.hom.FiniteType := by
    change (Spec.preimage (hV.fromSpec ≫ p)).hom.FiniteType
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), Spec.map_preimage]
    infer_instance
  have : Algebra.FiniteType k B := ht
  let : Algebra B R := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨y, hyV⟩
  let : Algebra k R := Langlands.AlgebraicGeometry.Picard.stalkAlgebraOver p y
  have : IsScalarTower k B R := by
    apply IsScalarTower.of_algebraMap_eq'
    change (Spec.preimage (Y.fromSpecStalk y ≫ p)).hom = (Y.presheaf.germ V y hyV).hom.comp t.hom
    rw [← hV.fromSpecStalk_eq_fromSpecStalk hyV, IsAffineOpen.fromSpecStalk, Category.assoc,
      ← Spec.map_preimage (hV.fromSpec ≫ p), ← Spec.map_comp, Spec.preimage_map]
    rfl
  let m := (hV.primeIdealOf ⟨y, hyV⟩).asIdeal
  have : m.IsMaximal := hV.primeIdealOf_isMaximal_of_isClosed ⟨y, hyV⟩ hy
  have : IsLocalization.AtPrime R m := hV.isLocalization_stalk ⟨y, hyV⟩
  have h := formallySmooth_of_dvr_localization k m R
  rw [← RingHom.formallySmooth_algebraMap,
    Langlands.AlgebraicGeometry.TangentSmoothness.stalkAlgebraOver_algebraMap] at h
  rw [Scheme.Hom.mem_smoothLocus]
  let z : PrimeSpectrum k := p y
  let f := (StructureSheaf.toStalk k z).hom
  have hf : Function.Bijective f := by
    let S := (structurePresheafInCommRingCat k).stalk z
    have he : z.asIdeal.primeCompl = nonZeroDivisors k := by
      ext r
      change r ∉ z.asIdeal ↔ r ∈ nonZeroDivisors k
      rw [z.asIdeal.eq_bot_of_prime, Ideal.mem_bot, mem_nonZeroDivisors_iff_ne_zero]
    have : IsFractionRing k S := by
      change IsLocalization (nonZeroDivisors k) S
      rw [← he]
      exact StructureSheaf.IsLocalization.to_stalk k z
    exact ⟨IsFractionRing.injective k S,
      IsFractionRing.surjective_iff_isField.mpr (Field.toIsField k)⟩
  let e := RingEquiv.ofBijective f hf
  have hcomp : ((p.stalkMap y).hom.comp f).comp e.symm.toRingHom = (p.stalkMap y).hom := by
    apply RingHom.ext
    intro r
    exact congrArg (p.stalkMap y).hom (e.apply_symm_apply r)
  exact hcomp ▸ (RingHom.FormallySmooth.of_bijective e.symm.bijective).comp h

end Langlands.AbelianScheme
