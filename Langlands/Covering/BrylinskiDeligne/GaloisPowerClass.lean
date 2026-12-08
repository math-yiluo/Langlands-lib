import Langlands.Covering.BrylinskiDeligne.LocalLGroup
import Langlands.Weil.Local.ExtensionNormReciprocity
import Langlands.Weil.Local.AssemblyProof
import Langlands.ClassFieldTheory.Local.NormExistenceProof
import Langlands.GaloisCohomology.Local.Arithmetic.Powers

/-! # The class in `Fˣ/Fˣⁿ` of an element of the absolute Galois group

Let `F` be a finite extension of `ℚ_p` and `n ≥ 1`. The homomorphism `weilPowerClass F n` from
the local Weil group `W_F` to the finite group `Fˣ/Fˣⁿ` is geometrically normalized local
reciprocity followed by the quotient map. This module extends it to the absolute Galois group
`Γ_F = Field.absoluteGaloisGroup F.Carrier` with its Krull topology:

* `exists_fixingSubgroup_le_ker_weilPowerClass`: there is a finite abelian extension `K` of `F`
  such that every Weil element whose image in `Γ_F` fixes `K` lies in the kernel of
  `weilPowerClass F n`. By the existence theorem of local class field theory the open subgroup
  `Fˣⁿ` of finite index contains the norm group of a finite abelian extension `K`, and an element
  of `W_F` has reciprocity image in that norm group exactly when its image in `Γ_F` fixes `K`.
* `galoisPowerClass F n : Γ_F →* Fˣ/Fˣⁿ`, obtained by factoring `weilPowerClass F n` through the
  finite quotient `Gal(K/F)` of `Γ_F`, onto which `W_F` maps because its image is dense.
* `galoisPowerClass_localProjection`: `galoisPowerClass F n (localProjection F w) =
  weilPowerClass F n w`; `isOpen_ker_galoisPowerClass` and `continuous_galoisPowerClass`: the
  kernel is open, so the homomorphism is continuous for the discrete topology of `Fˣ/Fˣⁿ`;
  `eq_galoisPowerClass`: it is the only homomorphism continuous for that topology with this
  property, because the image of `W_F` is dense in `Γ_F`.
-/

noncomputable section

universe u

open Langlands.GaloisCohomology Langlands.LocalClassField Langlands.LocalFactor.RankOne

namespace Langlands.Covering.BrylinskiDeligne

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (n : ℕ) [NeZero n]

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField

/-- There is a finite abelian extension `K` of `F` such that every element of the local Weil
group whose image in the absolute Galois group fixes `K` is in the kernel of
`weilPowerClass F n`: its reciprocity image is a norm from `K`, and the norms from `K` are
`n`-th powers. -/
theorem exists_fixingSubgroup_le_ker_weilPowerClass :
    ∃ K : FiniteAbelianExtension F.Carrier, ∀ w : Weil.Local.localWeilGroup F,
      Weil.Local.localProjection F w ∈ K.field.toIntermediateField.fixingSubgroup →
        weilPowerClass F n w = 1 := by
  have : CharZero F.Carrier :=
    charZero_of_injective_algebraMap (algebraMap (Padic p) F.Carrier).injective
  have hn : (n : F.Carrier) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hopen : IsOpen (unitsPow F.Carrier n : Set F.Carrierˣ) :=
    Local.isOpen_range_powMonoidHom hn
  have : Finite (F.Carrierˣ ⧸ unitsPow F.Carrier n) := Local.finite_quotient_range_powMonoidHom hn
  have : (unitsPow F.Carrier n).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨E, hEab, hEle⟩ :=
    ClassFieldTheory.Local.exists_finiteAbelian_normSubgroup_le F (unitsPow F.Carrier n) hopen
  have := hEab
  let K : FiniteAbelianExtension F.Carrier := ⟨{ toIntermediateField := E.field }, inferInstance⟩
  refine ⟨K, fun w hw => ?_⟩
  have hmem := (Weil.Local.reciprocityUnits_mem_normSubgroup_iff F
    (canonicalStandaloneReciprocity F) (canonicalStandaloneReciprocity_geometric F) K w).mpr hw
  rw [weilPowerClass_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact hEle hmem

/-- A finite abelian extension `K` of `F` such that the inverse image of its fixing subgroup under
`Weil.Local.localProjection F` is contained in the kernel of `weilPowerClass F n`, chosen by
`exists_fixingSubgroup_le_ker_weilPowerClass`. -/
def galoisPowerClassExtension : FiniteAbelianExtension F.Carrier :=
  (exists_fixingSubgroup_le_ker_weilPowerClass F n).choose

theorem galoisPowerClassExtension_spec (w : Weil.Local.localWeilGroup F)
    (hw : Weil.Local.localProjection F w ∈
      (galoisPowerClassExtension F n).field.toIntermediateField.fixingSubgroup) :
    weilPowerClass F n w = 1 :=
  (exists_fixingSubgroup_le_ker_weilPowerClass F n).choose_spec w hw

/-- Restriction from the local Weil group to the Galois group of `galoisPowerClassExtension F n`
over `F`. -/
def weilPowerClassRestriction :
    Weil.Local.localWeilGroup F →* (galoisPowerClassExtension F n).galoisGroup :=
  (galoisPowerClassExtension F n).restriction.toMonoidHom.comp
    (Weil.Local.localProjection F).toMonoidHom

/-- Restriction from the local Weil group to a finite Galois quotient of the absolute Galois
group is surjective, because the image of the Weil group is dense. -/
theorem weilPowerClassRestriction_surjective :
    Function.Surjective (weilPowerClassRestriction F n) := by
  have : CharZero F.Carrier :=
    charZero_of_injective_algebraMap (algebraMap (Padic p) F.Carrier).injective
  have : IsGalois F.Carrier (AlgebraicClosure F.Carrier) := ⟨⟩
  have hr : Function.Surjective ((galoisPowerClassExtension F n).restriction :
      Field.absoluteGaloisGroup F.Carrier → (galoisPowerClassExtension F n).galoisGroup) :=
    AlgEquiv.restrictNormalHom_surjective _
  intro g
  obtain ⟨σ, hσ⟩ := hr g
  have hopen : IsOpen ((galoisPowerClassExtension F n).restriction ⁻¹' {g}) :=
    (isOpen_discrete {g}).preimage (galoisPowerClassExtension F n).restriction.continuous
  obtain ⟨w, hw⟩ :=
    (Weil.Local.localProjection_denseRange F).exists_mem_open hopen ⟨σ, hσ⟩
  exact ⟨w, hw⟩

theorem ker_weilPowerClassRestriction_le :
    (weilPowerClassRestriction F n).ker ≤ (weilPowerClass F n).ker := by
  intro w hw
  refine galoisPowerClassExtension_spec F n w ?_
  exact ((galoisPowerClassExtension F n).restriction_eq_one_iff _).1 hw

/-- Weissman's `Γ_F → Fˣ/Fˣⁿ`: the extension of `weilPowerClass F n` to the absolute Galois
group, through the finite Galois quotient `Gal(K/F)` for `K = galoisPowerClassExtension F n`. -/
def galoisPowerClass : Field.absoluteGaloisGroup F.Carrier →* UnitsModPow F.Carrier n :=
  ((weilPowerClassRestriction F n).liftOfSurjective (weilPowerClassRestriction_surjective F n)
    ⟨weilPowerClass F n, ker_weilPowerClassRestriction_le F n⟩).comp
      (galoisPowerClassExtension F n).restriction.toMonoidHom

/-- On the image of the local Weil group, `galoisPowerClass` is `weilPowerClass`. -/
@[simp]
theorem galoisPowerClass_localProjection (w : Weil.Local.localWeilGroup F) :
    galoisPowerClass F n (Weil.Local.localProjection F w) = weilPowerClass F n w := by
  show (weilPowerClassRestriction F n).liftOfSurjective (weilPowerClassRestriction_surjective F n)
    ⟨weilPowerClass F n, ker_weilPowerClassRestriction_le F n⟩
      (weilPowerClassRestriction F n w) = _
  exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ w

/-- `galoisPowerClass F n` is trivial on the open subgroup fixing
`galoisPowerClassExtension F n`. -/
theorem fixingSubgroup_le_ker_galoisPowerClass :
    ((galoisPowerClassExtension F n).field.toIntermediateField.fixingSubgroup :
        Subgroup (Field.absoluteGaloisGroup F.Carrier)) ≤ (galoisPowerClass F n).ker := by
  intro σ hσ
  have h1 : (galoisPowerClassExtension F n).restriction σ = 1 :=
    ((galoisPowerClassExtension F n).restriction_eq_one_iff σ).2 hσ
  change (weilPowerClassRestriction F n).liftOfSurjective (weilPowerClassRestriction_surjective F n)
    ⟨weilPowerClass F n, ker_weilPowerClassRestriction_le F n⟩
      ((galoisPowerClassExtension F n).restriction σ) = 1
  rw [h1, map_one]

/-- The kernel of `galoisPowerClass F n` is open. -/
theorem isOpen_ker_galoisPowerClass :
    IsOpen ((galoisPowerClass F n).ker : Set (Field.absoluteGaloisGroup F.Carrier)) :=
  Subgroup.isOpen_mono (fixingSubgroup_le_ker_galoisPowerClass F n)
    (galoisPowerClassExtension F n).field.toIntermediateField.fixingSubgroup_isOpen

/-- `galoisPowerClass F n` is continuous for the discrete topology on `Fˣ/Fˣⁿ`. -/
theorem continuous_galoisPowerClass :
    @Continuous _ _ _ ⊥ (galoisPowerClass F n) := by
  let : TopologicalSpace (UnitsModPow F.Carrier n) := ⊥
  have : DiscreteTopology (UnitsModPow F.Carrier n) := ⟨rfl⟩
  exact (continuous_of_discreteTopology (f := (weilPowerClassRestriction F n).liftOfSurjective
    (weilPowerClassRestriction_surjective F n)
      ⟨weilPowerClass F n, ker_weilPowerClassRestriction_le F n⟩)).comp
    (galoisPowerClassExtension F n).restriction.continuous

/-- Uniqueness: a homomorphism `Γ_F → Fˣ/Fˣⁿ`, continuous for the discrete topology on
`Fˣ/Fˣⁿ`, that agrees with `weilPowerClass F n` on the image of the local Weil group is
`galoisPowerClass F n`. -/
theorem eq_galoisPowerClass (φ : Field.absoluteGaloisGroup F.Carrier →* UnitsModPow F.Carrier n)
    (hφ : @Continuous _ _ _ ⊥ φ)
    (h : ∀ w : Weil.Local.localWeilGroup F, φ (Weil.Local.localProjection F w) =
      weilPowerClass F n w) :
    φ = galoisPowerClass F n := by
  let : TopologicalSpace (UnitsModPow F.Carrier n) := ⊥
  have : DiscreteTopology (UnitsModPow F.Carrier n) := ⟨rfl⟩
  refine MonoidHom.ext fun σ => ?_
  have heq := (Weil.Local.localProjection_denseRange F).equalizer hφ
    (continuous_galoisPowerClass F n)
    (funext fun w => (h w).trans (galoisPowerClass_localProjection F n w).symm)
  exact congrFun heq σ

end Langlands.Covering.BrylinskiDeligne
