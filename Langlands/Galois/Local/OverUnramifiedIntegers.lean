import Langlands.Galois.Local.SeparableHenselian
import Langlands.Galois.Local.SeparableUnramifiedArithmeticProof
import Langlands.Galois.Local.ResidueProjectionIntegers
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Integers of finite extensions of the maximal unramified extension -/

noncomputable section

open IsLocalRing ValuativeRel Polynomial
open scoped NNReal

namespace Langlands.LocalGalois.Separable

universe u

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local instance overNormedField : NontriviallyNormedField F := localNormedField F
local instance overUltrametric : IsUltrametricDist F := localNormedField_ultrametric F
local instance overComplete : CompleteSpace F := localNormedField_complete F

variable (E : IntermediateField (inertiaFixedField F) (SeparableClosure F))

/-- The valuation of the separable closure restricted to an intermediate field `E` of
`F^sep / F^nr`. -/
def overValuation : Valuation E ℝ≥0 :=
  (sepClosureValuation F).comap (algebraMap E (SeparableClosure F))

/-- The valuation ring of `E`. -/
abbrev overIntegers : ValuationSubring E := (overValuation F E).valuationSubring

theorem mem_overIntegers_iff (x : E) :
    x ∈ overIntegers F E ↔ (x : SeparableClosure F) ∈ sepClosureIntegers F :=
  Iff.rfl

instance overValuation_extends :
    (fixedFieldValuation F).HasExtension (overValuation F E) where
  val_isEquiv_comap _ _ := Iff.rfl

instance overIntegers_algebra : Algebra (fixedFieldIntegers F) (overIntegers F E) :=
  Valuation.HasExtension.instAlgebraInteger (vR := fixedFieldValuation F) (vA := overValuation F E)

instance overIntegers_isLocalHom :
    IsLocalHom (algebraMap (fixedFieldIntegers F) (overIntegers F E)) :=
  haveI : IsLocalHom (algebraMap (inertiaFixedField F) E) :=
    ⟨fun a ha => isUnit_iff_ne_zero.mpr fun h => by
      rw [h, map_zero] at ha
      exact not_isUnit_zero ha⟩
  Valuation.HasExtension.instIsLocalHomValuationInteger

/-- The integers of `F^nr` act on `E` through `F^nr`. -/
instance fixedFieldIntegers_algebra_over : Algebra (fixedFieldIntegers F) E :=
  ((algebraMap (inertiaFixedField F) E).comp
    (algebraMap (fixedFieldIntegers F) (inertiaFixedField F))).toAlgebra

set_option synthInstance.maxHeartbeats 200000 in
instance fixedFieldIntegers_isScalarTower_over :
    IsScalarTower (fixedFieldIntegers F) (inertiaFixedField F) E :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance fixedFieldIntegers_isScalarTower_overIntegers :
    IsScalarTower (fixedFieldIntegers F) (overIntegers F E) E :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- Elements of `E` of valuation at most one are integral over the integers of `F^nr`. -/
theorem isIntegral_of_mem_overIntegers {x : E} (hx : x ∈ overIntegers F E) :
    IsIntegral (fixedFieldIntegers F) x := by
  have hint : IsIntegral 𝒪[F] (x : SeparableClosure F) :=
    (SepClosed.isIntegral_iff_mem_closureIntegers F (SeparableClosure F) _).mpr hx
  obtain ⟨p, hpm, hp⟩ := hint
  refine ⟨p.map (integerToFixedField F), hpm.map _, ?_⟩
  apply (algebraMap E (SeparableClosure F)).injective
  rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map]
  convert hp using 2
  all_goals rfl

/-- `overIntegers F E` is the integral closure of the integers of `F^nr` in `E`. -/
instance overIntegers_isIntegralClosure :
    IsIntegralClosure (overIntegers F E) (fixedFieldIntegers F) E where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {x} := by
    constructor
    · intro hx
      have hx' : IsIntegral (overIntegers F E) x := hx.tower_top
      exact (IsIntegrallyClosed.isIntegral_iff (R := overIntegers F E) (K := E)).mp hx'
    · rintro ⟨y, rfl⟩
      exact isIntegral_of_mem_overIntegers F E y.property

/-- A Galois automorphism of `F^sep` fixing `E` lies in the inertia group. -/
theorem mem_separableInertia_of_mem_fixingSubgroup (σ : Gal(SeparableClosure F/F))
    (hσ : σ ∈ (E.restrictScalars F).fixingSubgroup) : σ ∈ separableInertia F := by
  rw [← fixingSubgroup_inertiaFixedField]
  intro y
  exact hσ ⟨(y : SeparableClosure F), E.algebraMap_mem y⟩

/-- The valuation ring of `E` is Henselian. -/
theorem overIntegers_henselian : HenselianLocalRing (overIntegers F E) := by
  let A := sepClosureIntegers F
  let B := overIntegers F E
  let i : B →+* A :=
    { toFun := fun b => ⟨((b : E) : SeparableClosure F), b.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : HenselianLocalRing A := sepClosed_henselian (sepClosureIntegers F)
  have : IsLocalHom i := by
    refine ⟨fun x hx => ?_⟩
    have hx0 : (x : E) ≠ 0 := by
      intro h0
      have : i x = 0 := Subtype.ext (by
        change ((x : E) : SeparableClosure F) = 0
        rw [h0]
        rfl)
      rw [this] at hx
      exact not_isUnit_zero hx
    obtain ⟨u, hu⟩ := hx
    have hinv : (x : E)⁻¹ ∈ overIntegers F E := by
      rw [mem_overIntegers_iff]
      have h1 : (((u⁻¹ : Aˣ) : A) : SeparableClosure F) = ((x : E) : SeparableClosure F)⁻¹ := by
        have h2 := congrArg (fun z : A => (z : SeparableClosure F)) u.inv_mul
        rw [hu] at h2
        exact eq_inv_of_mul_eq_one_left h2
      change ((((x : E)⁻¹ : E)) : SeparableClosure F) ∈ sepClosureIntegers F
      rw [IntermediateField.coe_inv, ← h1]
      exact ((u⁻¹ : Aˣ) : A).property
    exact IsUnit.of_mul_eq_one (⟨(x : E)⁻¹, hinv⟩ : overIntegers F E)
      (Subtype.ext (mul_inv_cancel₀ hx0))
  have hi : Function.Injective i := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : A => (z : SeparableClosure F)) h
  refine { is_henselian := ?_ }
  intro f hf a₀ hroot hder
  let g := f.map i
  have hroot' : g.eval (i a₀) ∈ maximalIdeal A := by
    rw [eval_map_apply]
    exact map_nonunit i _ hroot
  have hder' : IsUnit (g.derivative.eval (i a₀)) := by
    rw [derivative_map, eval_map_apply]
    exact hder.map i
  obtain ⟨a, ha, hsub⟩ := HenselianLocalRing.is_henselian g (hf.map i) (i a₀) hroot' hder'
  have hres : residue A a = residue A (i a₀) := by
    rwa [← residue_eq_zero_iff, map_sub, sub_eq_zero] at hsub
  have hdera : IsUnit (g.derivative.eval a) := by
    apply isUnit_of_map_unit (residue A)
    rw [← eval_map_apply, hres, eval_map_apply]
    exact hder'.map (residue A)
  have hfix : (a : SeparableClosure F) ∈ E.restrictScalars F := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (E.restrictScalars F)]
    intro σ
    have hσ : σ.1 ∈ separableInertia F :=
      mem_separableInertia_of_mem_fixingSubgroup F E σ.1 σ.2
    let e : A →+* A := (integerAut F (SeparableClosure F) σ.1).toRingHom
    have he : e.comp i = i := by
      apply RingHom.ext
      intro x
      apply Subtype.ext
      change σ.1 ((x : E) : SeparableClosure F) = _
      exact σ.2 ⟨((x : E) : SeparableClosure F), (x : E).property⟩
    have hg : g.map e = g := by
      change (f.map i).map e = f.map i
      rw [Polynomial.map_map, he]
    have hea : g.eval (e a) = 0 := by
      rw [← hg, eval_map_apply, ha.eq_zero, map_zero]
    have hcong : a - e a ∈ maximalIdeal A := by
      rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
      exact ((mem_separableInertia_iff F σ.1).mp hσ a).symm
    have hae : a = e a :=
      IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub ha.eq_zero hea hcong hdera
    exact (congrArg (fun z : A => (z : SeparableClosure F)) hae).symm
  let b : B := ⟨⟨(a : SeparableClosure F), hfix⟩, a.property⟩
  have hb : i b = a := rfl
  refine ⟨b, ?_, ?_⟩
  · apply hi
    rw [map_zero, ← eval_map_apply, hb]
    exact ha.eq_zero
  · intro hu
    apply hsub
    rw [← hb, ← i.map_sub]
    exact hu.map i

section Finite

variable [FiniteDimensional (inertiaFixedField F) E]

instance overIntegers_isSeparable : Algebra.IsSeparable (inertiaFixedField F) E := by
  have : Algebra.IsSeparable (inertiaFixedField F) (SeparableClosure F) :=
    Algebra.isSeparable_tower_top_of_isSeparable F (inertiaFixedField F) (SeparableClosure F)
  exact Algebra.isSeparable_tower_bot_of_isSeparable (inertiaFixedField F) E (SeparableClosure F)

/-- The valuation ring of a finite extension of `F^nr` is Noetherian. -/
theorem overIntegers_isNoetherianRing : IsNoetherianRing (overIntegers F E) := by
  have : IsDiscreteValuationRing (fixedFieldIntegers F) := (separableUnramifiedArithmetic F).2.2.2.1
  exact IsIntegralClosure.isNoetherianRing (fixedFieldIntegers F) (inertiaFixedField F) E
    (overIntegers F E)

/-- The residue field of a finite extension of `F^nr` is that of `F^nr`. -/
theorem overIntegers_residue_bijective :
    Function.Bijective (algebraMap (ResidueField (fixedFieldIntegers F))
      (ResidueField (overIntegers F E))) := by
  have : IsDiscreteValuationRing (fixedFieldIntegers F) := (separableUnramifiedArithmetic F).2.2.2.1
  have : Module.Finite (fixedFieldIntegers F) (overIntegers F E) :=
    IsIntegralClosure.finite (fixedFieldIntegers F) (inertiaFixedField F) E (overIntegers F E)
  have : IsAlgClosed (ResidueField (fixedFieldIntegers F)) :=
    (fixedFieldResidueIsAlgClosure F).1
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

/-- The integers of `F^nr` surject onto the residue field of a finite extension. -/
theorem overIntegers_residue_surjective :
    Function.Surjective (algebraMap (fixedFieldIntegers F) (ResidueField (overIntegers F E))) := by
  intro z
  obtain ⟨w, rfl⟩ := (overIntegers_residue_bijective F E).2 z
  obtain ⟨o, rfl⟩ := residue_surjective w
  exact ⟨o, rfl⟩

/-- The residue field of a finite extension of `F^nr` is algebraically closed. -/
theorem overIntegers_residue_isAlgClosed : IsAlgClosed (ResidueField (overIntegers F E)) := by
  have : IsAlgClosed (ResidueField (fixedFieldIntegers F)) :=
    (fixedFieldResidueIsAlgClosure F).1
  exact IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective _ (overIntegers_residue_bijective F E))

end Finite

end Langlands.LocalGalois.Separable
