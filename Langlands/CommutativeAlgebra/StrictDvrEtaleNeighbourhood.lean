import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-! # Étale neighbourhoods of finite separable subextensions of a DVR -/

noncomputable section

universe u

open IsLocalRing
open scoped nonZeroDivisors

namespace Langlands.CommutativeAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A finite separable subextension of the fraction field of a
uniformizer-preserving DVR extension with separable residue extension has a
pointed étale neighbourhood over the original DVR. -/
theorem exists_etale_fractionRing_factorization
    {V W K E L : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Algebra V W]
    [IsLocalHom (algebraMap V W)] [Algebra.IsSeparable (ResidueField V) (ResidueField W)]
    [Field K] [Algebra V K] [IsFractionRing V K]
    [Field E] [Algebra K E] [Algebra V E] [IsScalarTower V K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    [Field L] [Algebra W L] [IsFractionRing W L] [Algebra V L] [IsScalarTower V W L]
    (hmax : (maximalIdeal V).map (algebraMap V W) = maximalIdeal W)
    (e : E →ₐ[V] L) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra V S) (_ : Algebra S E),
      Algebra.Etale V S ∧ IsScalarTower V S E ∧
      IsLocalization (Algebra.algebraMapSubmonoid S V⁰) E ∧
      ∃ i : S →ₐ[V] W,
        (algebraMap W L).comp i.toRingHom = e.toRingHom.comp (algebraMap S E) := by
  let A : Type u := integralClosure V E
  let h (a : A) : IsIntegral W (e (a : E)) := (a.property.map e).tower_top
  let lift (a : A) : W := IsIntegralClosure.mk' W (e (a : E)) (h a)
  have hlift (a : A) : algebraMap W L (lift a) = e (a : E) :=
    IsIntegralClosure.algebraMap_mk' _ _ _
  let f : A →ₐ[V] W :=
    { toFun := lift
      map_one' := by apply IsFractionRing.injective W L; simp [hlift]
      map_zero' := by apply IsFractionRing.injective W L; simp [hlift]
      map_mul' x y := by
        apply IsFractionRing.injective W L
        simp only [hlift, map_mul]
        exact map_mul e (x : E) (y : E)
      map_add' x y := by
        apply IsFractionRing.injective W L
        simp only [hlift, map_add]
        exact map_add e (x : E) (y : E)
      commutes' v := by
        apply IsFractionRing.injective W L
        rw [hlift, ← IsScalarTower.algebraMap_apply V W L]
        exact e.commutes v }
  have hf (a : A) : algebraMap W L (f a) = e (algebraMap A E a) := hlift a
  have hVE : Function.Injective (algebraMap V E) := by
    rw [IsScalarTower.algebraMap_eq V K E]
    exact (algebraMap K E).injective.comp (IsFractionRing.injective V K)
  have hVA : Function.Injective (algebraMap V A) := by
    refine Function.Injective.of_comp (f := algebraMap A E) (g := algebraMap V A) ?_
    simpa only [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq] using hVE
  let : Module.Finite V A := IsIntegralClosure.finite V K E A
  let : IsDedekindDomain A := IsIntegralClosure.isDedekindDomain V K E A
  let : Module.IsTorsionFree V A := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (fun _ _ h => hVA h)
  let : Module.Flat V A := inferInstance
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hπW : Irreducible (algebraMap V W π) := by
    apply (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    rw [← hmax, hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  let P := (maximalIdeal W).comap f.toRingHom
  let : P.IsPrime := Ideal.IsPrime.comap _
  have hP : P ≠ ⊥ := by
    intro hp
    have hm : algebraMap V A π ∈ P := by
      change f (algebraMap V A π) ∈ maximalIdeal W
      rw [f.commutes]
      exact (mem_maximalIdeal _).mpr hπW.not_isUnit
    rw [hp, Ideal.mem_bot] at hm
    exact hπ.ne_zero (hVA (hm.trans (map_zero _).symm))
  let Aₚ := Localization.AtPrime P
  let : IsDiscreteValuationRing Aₚ :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hP Aₚ
  have hu (a : P.primeCompl) : IsUnit (f a) := notMem_maximalIdeal.mp a.property
  let fₚ : Aₚ →ₐ[V] W := IsLocalization.liftAlgHom hu
  have hfₚ (a : A) : fₚ (algebraMap A Aₚ a) = f a := IsLocalization.lift_eq hu a
  let : IsLocalHom fₚ.toRingHom := ⟨fun a ha => by
    obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl a
    have heq := congrArg fₚ (IsLocalization.mk'_spec Aₚ b s)
    rw [map_mul, hfₚ, hfₚ] at heq
    have hb : IsUnit (f b) := heq ▸ ha.mul (hu s)
    exact (IsLocalization.AtPrime.isUnit_mk'_iff (S := Aₚ) P b s).mpr
      (notMem_maximalIdeal.mpr hb)⟩
  let : IsLocalHom (algebraMap V Aₚ) := by
    have : IsLocalHom (fₚ.toRingHom.comp (algebraMap V Aₚ)) := by
      exact fₚ.comp_algebraMap.symm ▸ ‹IsLocalHom (algebraMap V W)›
    exact isLocalHom_of_comp (algebraMap V Aₚ) fₚ.toRingHom
  let φ : ResidueField Aₚ →ₐ[ResidueField V] ResidueField W :=
    { __ := ResidueField.map fₚ.toRingHom
      commutes' r := by
        obtain ⟨a, rfl⟩ := residue_surjective r
        change ResidueField.map fₚ.toRingHom
          (algebraMap (ResidueField V) (ResidueField Aₚ) (residue V a)) = _
        rw [ResidueField.algebraMap_residue, ResidueField.map_residue, ResidueField.algebraMap_residue]
        exact congrArg (residue W) (fₚ.commutes a) }
  let : Algebra.IsSeparable (ResidueField V) (ResidueField Aₚ) :=
    Algebra.IsSeparable.of_algHom _ _ φ
  have hπA : Irreducible (algebraMap V Aₚ π) := by
    apply Irreducible.of_map (f := fₚ.toRingHom)
    change Irreducible (fₚ (algebraMap V Aₚ π))
    rwa [fₚ.commutes]
  let : Algebra.IsUnramifiedAt V P := Algebra.FormallyUnramified.of_map_maximalIdeal (by
    rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, hπA.maximalIdeal_eq])
  let : Algebra.FinitePresentation V A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let : Algebra.IsEtaleAt V P := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat P
  obtain ⟨s, hs, hS⟩ := Algebra.exists_etale_of_isEtaleAt (R := V) P
  let S := Localization.Away s
  have hsE : IsUnit (algebraMap A E s) := isUnit_iff_ne_zero.mpr (by
    intro hz
    change (s : E) = 0 at hz
    exact hs ((Subtype.ext hz : s = 0) ▸ P.zero_mem))
  let j : S →ₐ[A] E := IsLocalization.Away.liftAlgHom s (f := Algebra.ofId A E) hsE
  let : Algebra S E := j.toRingHom.toAlgebra
  let : IsScalarTower A S E := IsScalarTower.of_algHom j
  let : IsScalarTower V S E := IsScalarTower.of_algHom (j.restrictScalars V)
  let : IsFractionRing A E := integralClosure.isFractionRing_of_finite_extension (A := V) K E
  let : IsFractionRing S E := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (Submonoid.powers s) S E
  let : IsLocalization (Algebra.algebraMapSubmonoid A V⁰) E :=
    IsIntegralClosure.isLocalization V K E A
  have hSE : IsLocalization (Algebra.algebraMapSubmonoid S V⁰) E := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, v, hv, rfl⟩
      rw [← IsScalarTower.algebraMap_apply V S E]
      exact isUnit_iff_ne_zero.mpr
        (map_ne_zero_of_mem_nonZeroDivisors _ hVE hv)
    · intro x
      obtain ⟨⟨a, ⟨_, v, hv, rfl⟩⟩, hx⟩ :=
        IsLocalization.surj (Algebra.algebraMapSubmonoid A V⁰) x
      refine ⟨⟨algebraMap A S a, ⟨algebraMap V S v, v, hv, rfl⟩⟩, ?_⟩
      simpa only [← IsScalarTower.algebraMap_apply V S E, ← IsScalarTower.algebraMap_apply A S E,
        ← IsScalarTower.algebraMap_apply V A E] using hx
    · intro a b h
      exact ⟨1, by simpa only [OneMemClass.coe_one, one_mul] using IsFractionRing.injective S E h⟩
  have hsW : IsUnit (f s) := notMem_maximalIdeal.mp hs
  let i : S →ₐ[V] W := IsLocalization.Away.liftAlgHom s hsW
  refine ⟨S, inferInstance, inferInstance, inferInstance, hS, inferInstance, hSE, i, ?_⟩
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  ext a
  exact (congrArg (algebraMap W L) (IsLocalization.Away.lift_eq s hsW a)).trans
    ((hf a).trans (congrArg e (IsLocalization.Away.lift_eq s hsE a)).symm)

end Langlands.CommutativeAlgebra
