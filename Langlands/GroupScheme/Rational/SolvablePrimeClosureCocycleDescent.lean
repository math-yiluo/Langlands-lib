import Langlands.FieldTheory.SolvablePrimeClosure
import Langlands.GroupScheme.Rational.FiniteFieldCocycleTorusReduction
import Langlands.GroupScheme.Rational.SolvableCocycleDescent
import Mathlib.FieldTheory.Galois.Infinite

/-! # Finite descent of triviality from a solvable-prime compositum -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IntermediateField
open Langlands.AlgebraicGeometry.PointTopology Langlands.FieldTheory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.GaloisCocycle

set_option backward.isDefEq.respectTransparency false

/-- A cochain trivializing a natural cocycle after base change to the solvable-prime
compositum can be descended to a finite Galois stage. -/
def SolvablePrimeClosureCocycleDescentStatement : Prop :=
  ∀ (K : Type u) [Field K] (G : GroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (P : ℕ → Prop)
    (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (ξ : Cocycle G (cover K L)),
    let C : IntermediateField K (SeparableClosure K) := solvablePrimeClosure P
    (ξ.baseChangePullback (Spec.algebraMap K C)).IsTrivial →
    ∃ E : IntermediateField K (SeparableClosure K), IsSolvablePrimeStage P E ∧
      (ξ.baseChangePullback (Spec.algebraMap K E)).IsTrivial

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}

private theorem stage_of_finite_galois_le_closure {P : ℕ → Prop}
    {D : IntermediateField K (SeparableClosure K)} [FiniteDimensional K D] [IsGalois K D]
    (hle : D ≤ solvablePrimeClosure P) : IsSolvablePrimeStage P D := by
  obtain ⟨d, hd⟩ := Field.exists_primitive_element K D
  have hgen : K⟮(d : SeparableClosure K)⟯ = D := by
    simpa only [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] using
      congrArg IntermediateField.lift hd
  obtain ⟨F, hF, hdF⟩ := exists_solvablePrimeStage_of_finite (P := P)
    (Set.finite_singleton (d : SeparableClosure K)) (by rintro _ rfl; exact hle d.2)
  have hDF : D ≤ F := hgen ▸ IntermediateField.adjoin_le_iff.mpr hdF
  have : FiniteDimensional K F := hF.1
  have : IsGalois K F := hF.2.1
  have : Group.IsSolvable (F ≃ₐ[K] F) := hF.2.2.1
  let : Algebra D F := (IntermediateField.inclusion hDF).toAlgebra
  have : IsScalarTower K D F := IsScalarTower.of_algebraMap_eq' rfl
  have hsolv : Group.IsSolvable (D ≃ₐ[K] D) :=
    Group.isSolvable_of_surjective (AlgEquiv.restrictNormalHom_surjective (K₁ := D) F)
  refine ⟨inferInstance, inferInstance, hsolv, fun q hq hqD => ?_⟩
  exact hF.2.2.2 q hq (hqD.trans (IntermediateField.finrank_dvd_of_le_right hDF))

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem solvablePrimeClosureCocycleDescent : SolvablePrimeClosureCocycleDescentStatement.{u} := by
  intro K _ G _ _ P L _ _ _ _ ξ C h
  let Ω := SeparableClosure K
  let jΩ : L →ₐ[K] Ω := IsSepClosed.lift
  let : Algebra L Ω := jΩ.toAlgebra
  have : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq fun x => (jΩ.commutes x).symm
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hsc : (scalarExtension (K := C) (M := Ω) ξ).IsTrivial := h.refine _
  obtain ⟨b, hb⟩ := hsc
  let fΩ := scalarExtensionPointsEquiv G b
  have hfΩ (τ : Ω ≃ₐ[C] Ω) :
      value (ξ.refine (coverMap K L Ω)) (τ.restrictScalars K) =
        fΩ * (GaloisPoint.conjugate K Ω G (τ.restrictScalars K) fΩ)⁻¹ := by
    have hbτ := hb (𝟙 _) (arrow C Ω τ)
    change value (scalarExtension (K := C) (M := Ω) ξ) τ =
      (𝟙 _ ≫ b) * (GaloisPoint.conjugate C Ω _ τ b)⁻¹ at hbτ
    rw [Category.id_comp] at hbτ
    rw [← scalarExtensionPointsEquiv_value, hbτ, map_mul, map_inv,
      scalarExtensionPointsEquiv_conjugate]
    rfl
  obtain ⟨A, hAfin, -, fA, hfA⟩ := Cocycle.exists_finite_factor G fΩ (∅ : Set Ω)
  have : FiniteDimensional K jΩ.fieldRange := jΩ.equivFieldRange.toLinearEquiv.finiteDimensional
  let B := A ⊔ jΩ.fieldRange
  let M := IntermediateField.normalClosure K B Ω
  have : FiniteDimensional K M := normalClosure.is_finiteDimensional K B Ω
  have hAM : A ≤ M := le_sup_left.trans B.le_normalClosure
  have hLM : jΩ.fieldRange ≤ M := le_sup_right.trans B.le_normalClosure
  let j : L →ₐ[K] M := jΩ.codRestrict M.toSubalgebra fun x => hLM ⟨x, rfl⟩
  let : Algebra L M := j.toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  let fM : G.affinePoints (CommAlgCat.of K M) := ringTestMap K (IntermediateField.inclusion hAM) ≫ fA
  have hfM : GaloisPoint.relativeExtend K M Ω G fM = fΩ := by
    change ringTestMap K M.val ≫ (ringTestMap K (IntermediateField.inclusion hAM) ≫ fA) = fΩ
    rw [← Category.assoc, ← ringTestMap_comp]
    exact hfA
  have hmap : coverMap K M Ω ≫ coverMap K L M = coverMap K L Ω := by
    change ringTestMap K M.val ≫ ringTestMap K j = ringTestMap K jΩ
    rw [← ringTestMap_comp]
    rfl
  let D : IntermediateField K Ω := C ⊓ M
  have hDM : D ≤ M := inf_le_right
  let : Algebra D M := (IntermediateField.inclusion hDM).toAlgebra
  have : IsScalarTower K D M := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional K D := FiniteDimensional.left K D M
  have : IsGalois K D := {
    to_isSeparable := inferInstance
    to_normal := IntermediateField.normal_inf K Ω C M }
  have : FiniteDimensional D M := Module.Finite.of_restrictScalars_finite K D M
  have : IsGalois D M := IsGalois.tower_top_of_isGalois K D M
  have hstage : IsSolvablePrimeStage P D := stage_of_finite_galois_le_closure inf_le_left
  refine ⟨D, hstage, isTrivial_baseChange_of_scalarExtension (M := M) ξ ?_⟩
  apply (isTrivial_iff _).mpr
  refine ⟨(scalarExtensionPointsEquiv G).symm fM, fun τ => ?_⟩
  -- The fixed field of the restricted subgroup is the intersection with the compositum.
  let H := C.fixingSubgroup
  let r : (Ω ≃ₐ[K] Ω) →* (M ≃ₐ[K] M) := AlgEquiv.restrictNormalHom M
  have hfix : D = lift (fixedField (H.map r)) := by
    have h := InfiniteGalois.restrict_fixedField C.fixingSubgroup M
    rw [InfiniteGalois.fixedField_fixingSubgroup] at h
    exact h
  have hmem : τ.restrictScalars K ∈ H.map r := by
    rw [← IntermediateField.fixingSubgroup_fixedField (H.map r)]
    apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
    intro x hx
    have hd : (x : Ω) ∈ D := by
      rw [hfix]
      exact (IntermediateField.mem_lift x).mpr hx
    have hx' : algebraMap D M ⟨x, hd⟩ = x := Subtype.ext rfl
    rw [← hx']
    exact τ.commutes _
  obtain ⟨σ, hσ, hr⟩ := hmem
  let σC : Ω ≃ₐ[C] Ω := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun x =>
    (IntermediateField.mem_fixingSubgroup_iff C σ).mp hσ x x.2)
  have hr' : σ.restrictNormal M = τ.restrictScalars K := hr
  apply (scalarExtensionPointsEquiv G).injective
  rw [scalarExtensionPointsEquiv_value, map_mul, map_inv, scalarExtensionPointsEquiv_conjugate,
    MulEquiv.apply_symm_apply]
  change value (ξ.refine (coverMap K L M)) (τ.restrictScalars K) =
    fM * (GaloisPoint.conjugate K M G (τ.restrictScalars K) fM)⁻¹
  apply GaloisPoint.relativeExtend_injective K M Ω G
  rw [← hr', map_mul, map_inv, GaloisPoint.relativeExtend_conjugate, hfM, ← value_refine]
  have hvalue : value ((ξ.refine (coverMap K L M)).refine (coverMap K M Ω)) σ =
      value (ξ.refine (coverMap K L Ω)) σ := by
    simp only [value, Cocycle.refine_toFun, Category.assoc, hmap]
  rw [hvalue]
  exact hfΩ σC

/-- If the prime-degree cases hold over finite intermediate fields, triviality after
extension to the solvable-prime compositum implies triviality over the base. -/
theorem isTrivial_of_solvablePrimeClosure_of_baseChangePullback_isTrivial
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (P : ℕ → Prop)
    (hcyc : ∀ (F : IntermediateField K (SeparableClosure K)) [FiniteDimensional K F]
      (F₁ : Type u) [Field F₁] [Algebra F F₁] [FiniteDimensional F F₁] [IsGalois F F₁],
      (Module.finrank F F₁).Prime → P (Module.finrank F F₁) →
      ∀ ζ : Cocycle ((GroupScheme.baseChange (Spec.algebraMap K F)).obj G)
        (cover F F₁), ζ.IsTrivial)
    (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (ξ : Cocycle G (cover K L))
    (h : (ξ.baseChangePullback
      (Spec.algebraMap K (solvablePrimeClosure P : IntermediateField K (SeparableClosure K)))).IsTrivial) :
    ξ.IsTrivial := by
  obtain ⟨E, ⟨hfin, hgal, hsolv, hp⟩, hE⟩ := solvablePrimeClosureCocycleDescent K G P L ξ h
  exact isTrivial_of_solvable_of_baseChangePullback_isTrivial P hcyc E hp L ξ hE

end Langlands.GroupScheme.GaloisCocycle
