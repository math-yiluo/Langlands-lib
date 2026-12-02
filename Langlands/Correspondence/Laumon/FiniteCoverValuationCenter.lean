import Langlands.Correspondence.Laumon.CurveSemilocalRing
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Centers of function-field valuations under integral morphisms

A valuation of the function field of an integral scheme is centered at a point if its
valuation ring dominates the stalk. The condition can be tested on an affine neighborhood.
For an integral morphism, a center of the restricted valuation determines a unique center
in the fiber.
-/

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace Langlands.Henniart.Laumon

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  {Γ Δ : Type*} [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]

/-- The valuation ring of `v` dominates the local ring at `x` inside the function field. -/
def IsValuationCenter (x : X) (v : Valuation X.functionField Γ) : Prop :=
  ∀ a : X.presheaf.stalk x, v (algebraMap (X.presheaf.stalk x) X.functionField a) ≤ 1 ∧
    (v (algebraMap (X.presheaf.stalk x) X.functionField a) < 1 ↔
      a ∈ maximalIdeal (X.presheaf.stalk x))

/-- Equivalent valuations have the same centers. -/
theorem IsValuationCenter.of_isEquiv {x : X} {v : Valuation X.functionField Γ}
    {w : Valuation X.functionField Δ} (h : IsValuationCenter x v) (he : v.IsEquiv w) :
    IsValuationCenter x w := fun a ↦
  ⟨he.le_one_iff_le_one.mp (h a).1, he.lt_one_iff_lt_one.symm.trans (h a).2⟩

/-- A center in an affine open is determined by the elements of value less than one among
its sections, provided every section has value at most one. -/
theorem isValuationCenter_iff_on_affine {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) (x : U)
    (v : Valuation X.functionField Γ) :
    IsValuationCenter x.1 v ↔ ∀ a : Γ(X, U), v (algebraMap Γ(X, U) X.functionField a) ≤ 1 ∧
      (v (algebraMap Γ(X, U) X.functionField a) < 1 ↔ a ∈ (hU.primeIdealOf x).asIdeal) := by
  let A := X.presheaf.stalk x.1
  let p := (hU.primeIdealOf x).asIdeal
  let : Algebra Γ(X, U) A := TopCat.Presheaf.algebra_section_stalk X.presheaf x
  have : IsLocalization.AtPrime A p := hU.isLocalization_stalk x
  have hmem (a : Γ(X, U)) : algebraMap Γ(X, U) A a ∈ maximalIdeal A ↔ a ∈ p :=
    IsLocalization.AtPrime.to_map_mem_maximal_iff A p a
  have hval (a : Γ(X, U)) :
      v (algebraMap A X.functionField (algebraMap Γ(X, U) A a)) =
        v (algebraMap Γ(X, U) X.functionField a) :=
    congrArg v (IsScalarTower.algebraMap_apply Γ(X, U) A X.functionField a).symm
  constructor
  · intro h a
    have ha := h (algebraMap Γ(X, U) A a)
    change v (algebraMap A X.functionField (algebraMap Γ(X, U) A a)) ≤ 1 ∧
      (v (algebraMap A X.functionField (algebraMap Γ(X, U) A a)) < 1 ↔
        algebraMap Γ(X, U) A a ∈ maximalIdeal A) at ha
    simpa only [hmem, hval] using ha
  · intro h b
    obtain ⟨⟨a, s⟩, hab⟩ := IsLocalization.surj p.primeCompl b
    change b * algebraMap Γ(X, U) A s = algebraMap Γ(X, U) A a at hab
    have hs : v (algebraMap Γ(X, U) X.functionField s) = 1 :=
      le_antisymm (h s).1 (le_of_not_gt fun hlt ↦ s.2 ((h s).2.mp hlt))
    have hb : v (algebraMap A X.functionField b) = v (algebraMap Γ(X, U) X.functionField a) := by
      have he := congrArg (fun t : A ↦ v (algebraMap A X.functionField t)) hab
      simpa only [map_mul, hval, hs, mul_one] using he
    change v (algebraMap A X.functionField b) ≤ 1 ∧
      (v (algebraMap A X.functionField b) < 1 ↔ b ∈ maximalIdeal A)
    rw [hb]
    refine ⟨(h a).1, (h a).2.trans ?_⟩
    rw [← hmem, ← hab]
    exact Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units A s)

/-- Restricting a function-field valuation along a dominant morphism sends its center to the
image point. -/
theorem IsValuationCenter.image {y : Y} {v : Valuation Y.functionField Γ}
    (h : IsValuationCenter y v) (f : Y ⟶ X)
    (hgen : f (genericPoint Y) = genericPoint X) :
    IsValuationCenter (f y) (v.comap (f.functionFieldMap hgen).hom) := by
  intro a
  change v ((f.functionFieldMap hgen).hom (algebraMap _ X.functionField a)) ≤ 1 ∧
    (v ((f.functionFieldMap hgen).hom (algebraMap _ X.functionField a)) < 1 ↔ a ∈ maximalIdeal _)
  rw [functionFieldMap_algebraMap f hgen y a]
  refine ⟨(h (f.stalkMap y a)).1, (h (f.stalkMap y a)).2.trans ?_⟩
  change a ∈ (maximalIdeal _).comap (f.stalkMap y).hom ↔ _
  rw [IsLocalRing.maximalIdeal_comap]

/-- A valuation on the source function field of a dominant integral morphism has a unique
center over any center of its restriction. -/
theorem existsUnique_valuationCenter_over (f : Y ⟶ X) [IsIntegralHom f]
    (hgen : f (genericPoint Y) = genericPoint X) {x : X} (v : Valuation Y.functionField Γ)
    (hx : IsValuationCenter x (v.comap (f.functionFieldMap hgen).hom)) :
    ∃! y : Y, f y = x ∧ IsValuationCenter y v := by
  let U := (X.affineCover.f (X.affineCover.idx x)).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange _
  have hxU : x ∈ U := X.affineCover.covers x
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  let V := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage f
  have hηU : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hxU⟩
  have hηV : genericPoint Y ∈ V := show f (genericPoint Y) ∈ U from hgen ▸ hηU
  have : Nonempty V := ⟨⟨genericPoint Y, hηV⟩⟩
  let ρ : Γ(X, U) →+* Γ(Y, V) := (f.app U).hom
  let j := algebraMap Γ(Y, V) Y.functionField
  have hcomm (a : Γ(X, U)) :
      (f.functionFieldMap hgen).hom (algebraMap Γ(X, U) X.functionField a) = j (ρ a) := by
    change f.functionFieldMap hgen (X.presheaf.germ U (genericPoint X) hηU a) =
      Y.presheaf.germ V (genericPoint Y) hηV (f.app U a)
    rw [Scheme.Hom.functionFieldMap, CommRingCat.comp_apply,
      ← CommRingCat.comp_apply (X.presheaf.germ U _ hηU), TopCat.Presheaf.germ_stalkSpecializes,
      Scheme.Hom.germ_stalkMap_apply]
  have hbase (a : Γ(X, U)) : v (j (ρ a)) ≤ 1 ∧
      (v (j (ρ a)) < 1 ↔ a ∈ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal) := by
    rw [← hcomm]
    exact (isValuationCenter_iff_on_affine hU ⟨x, hxU⟩ _).mp hx a
  let i : Γ(X, U) →+* v.valuationSubring :=
    (j.comp ρ).codRestrict v.valuationSubring.toSubring fun a ↦ (hbase a).1
  let : Algebra Γ(X, U) Γ(Y, V) := ρ.toAlgebra
  have hB (b : Γ(Y, V)) : v (j b) ≤ 1 :=
    (Valuation.valuationSubring.integers v).isIntegral_iff_v_le_one.mp
      (IsIntegral.map_of_comp_eq i j (RingHom.ext fun _ ↦ rfl) (f.isIntegral_app U hU b))
  let iB : Γ(Y, V) →+* v.valuationSubring := j.codRestrict v.valuationSubring.toSubring hB
  let p : PrimeSpectrum Γ(Y, V) := ⟨(maximalIdeal _).comap iB, Ideal.comap_isPrime iB _⟩
  have hp (b : Γ(Y, V)) : b ∈ p.asIdeal ↔ v (j b) < 1 := v.mem_maximalIdeal_iff
  have hpX : p.comap ρ = hU.primeIdealOf ⟨x, hxU⟩ := by
    apply PrimeSpectrum.ext
    ext a
    exact (hp (ρ a)).trans (hbase a).2
  have hcenter (z : V) : IsValuationCenter z.1 v ↔ hV.primeIdealOf z = p := by
    rw [isValuationCenter_iff_on_affine hV z v]
    constructor
    · intro hz
      exact PrimeSpectrum.ext (Ideal.ext fun b ↦ (hz b).2.symm.trans (hp b).symm)
    · intro hz b
      rw [hz]
      exact ⟨hB b, (hp b).symm⟩
  let y : V := hV.isoSpec.inv (p : Spec Γ(Y, V))
  have hy : hV.primeIdealOf y = p := by
    change (hV.isoSpec.inv ≫ hV.isoSpec.hom) (p : Spec Γ(Y, V)) =
      (𝟙 (Spec Γ(Y, V))) (p : Spec Γ(Y, V))
    exact congrArg (fun (g : Spec Γ(Y, V) ⟶ Spec Γ(Y, V)) ↦ g (p : Spec Γ(Y, V)))
      hV.isoSpec.inv_hom_id
  have hfy : f y.1 = x := by
    have he := IsAffineOpen.comap_primeIdealOf_appLE U hU V hV le_rfl y.2
    rw [Scheme.Hom.appLE_eq_app] at he
    change PrimeSpectrum.comap ρ (hV.primeIdealOf y) =
      hU.primeIdealOf ⟨f y.1, (show f y.1 ∈ U from y.2)⟩ at he
    rw [hy, hpX] at he
    simpa only [hU.fromSpec_primeIdealOf] using
      congrArg (fun q : PrimeSpectrum Γ(X, U) ↦ hU.fromSpec q) he.symm
  refine ⟨y.1, ⟨hfy, (hcenter y).mpr hy⟩, ?_⟩
  rintro z ⟨hfz, hz⟩
  have hzV : z ∈ V := show f z ∈ U from hfz ▸ hxU
  have he := (hcenter ⟨z, hzV⟩).mp hz
  have h := congrArg (fun q : PrimeSpectrum Γ(Y, V) ↦ hV.fromSpec q) (he.trans hy.symm)
  rwa [hV.fromSpec_primeIdealOf, hV.fromSpec_primeIdealOf] at h

end Langlands.Henniart.Laumon
