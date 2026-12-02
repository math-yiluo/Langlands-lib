import Langlands.GroupScheme.Rational.ParabolicRootPresentationIntrinsicRoots
import Langlands.GroupScheme.Rational.ParabolicRootConeEvaluation
import Langlands.Representation.Plancherel.SplitTorusRealPartLaws
import Langlands.Representation.Jacquet.StandardDynamicConstantTerm

/-! # Unitary exponents detected by a contracting cocharacter -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Plancherel Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Plancherel.SplitTorus

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {A : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The valuation of `c(t)` is the cocharacter `c` times the order of `t`. -/
theorem valuation_cocharacterPoints (hA : IsSplitTorus A.toGrp)
    (t : Fˣ) (c : cocharacterLattice A) :
    (valuation hA (CocharacterUniformizer.cocharacterPoints F A c t)).toAdd =
      ((fieldOrderUnits F t).toAdd : ℝ) ⊗ₜ[ℤ] c := by
  symm
  apply (BruhatTits.Cartan.eq_centralizerValuation_iff _ _ _ _).mpr
  intro α
  rw [BruhatTits.Cartan.characterRestriction, AddMonoidHom.comp_apply,
    characterRestrict_id, AddMonoidHom.id_apply, eval_tmul]
  have he := CocharacterUniformizer.rationalCharacterEval_cocharacterPoints F A
    (rationalCharacters.equivCharacterLattice A α) c t
  rw [rationalCharacterValuation_apply]
  rw [show rationalCharacterEval α (CocharacterUniformizer.cocharacterPoints F A c t) =
    t ^ latticePairing A (rationalCharacters.equivCharacterLattice A α) c from he,
    map_zpow, toAdd_zpow, smul_eq_mul, Int.cast_mul, mul_comm]
  rfl

end Langlands.Plancherel.SplitTorus

namespace Langlands.GroupScheme.ParabolicRootPresentation

variable {F : Type u} [Field F]
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {G P M U : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [Smooth G.X.hom] {p : P ⟶ G} {l : M ⟶ P} {r : U ⟶ P} {a : A.toGrp ⟶ M}
  (pres : ParabolicRootPresentation p l a) (hr : LeviSubgroup.IsGeometricUnipotentRadical r)

/-- Evaluation on a cocharacter of the Levi split component. -/
def cocharacterEvaluation (c : cocharacterLattice A) : Vstar A →ₗ[ℝ] ℝ :=
  (pair A).flip ((1 : ℝ) ⊗ₜ[ℤ] c)

include hr

theorem cocharacterEvaluation_pos_of_mem_restrictedRoots
    (c : cocharacterLattice A)
    (hc : SubgroupFunctor.range (r ≫ p) =
      Dynamic.unipotent (CommGroupScheme.groupHom c ≫ a ≫ l ≫ p))
    {β : Vstar A} (hβ : β ∈ pres.restrictedRoots) :
    0 < cocharacterEvaluation c β := by
  obtain ⟨α, hα, rfl⟩ := pres.restrictedRoots_subset_image_intrinsicPositiveRoots hβ
  have hs : IsSplitTorus A.toGrp := pres.isCompatible.splitComponent.isCentralSplitTorus.1.1
  have hroot := pres.intrinsicPositiveRoots_eq_subgroupRelativeRoots hr
  rw [hc, RelativeRoot.subgroupRelativeRoots_dynamicUnipotent (a ≫ l ≫ p) hs c] at hroot
  have hpos := (hroot ▸ hα).2
  change 0 < pair A ((1 : ℝ) ⊗ₜ[ℤ] α) ((1 : ℝ) ⊗ₜ[ℤ] c)
  simpa using (show 0 < (latticePairing A α c : ℝ) by exact_mod_cast hpos)

/-- On the nonnegative root cone the contracting evaluation vanishes only at zero. -/
theorem cocharacterEvaluation_eq_zero_iff_of_mem_nonnegCone
    (c : cocharacterLattice A)
    (hc : SubgroupFunctor.range (r ≫ p) =
      Dynamic.unipotent (CommGroupScheme.groupHom c ≫ a ≫ l ≫ p))
    {x : Vstar A} (hx : x ∈ pres.nonnegCone) :
    cocharacterEvaluation c x = 0 ↔ x = 0 := by
  obtain ⟨d, hd, rfl⟩ := (RootCombination.mem_nonneg pres.finite_restrictedRoots).mp hx
  let ev := cocharacterEvaluation c
  have hp (β) (hβ : β ∈ pres.finite_restrictedRoots.toFinset) : 0 < ev β :=
    pres.cocharacterEvaluation_pos_of_mem_restrictedRoots hr c hc
      (pres.finite_restrictedRoots.mem_toFinset.mp hβ)
  constructor
  · intro hz
    change ev _ = 0 at hz
    rw [map_sum] at hz
    have hnonneg (β) (hβ : β ∈ pres.finite_restrictedRoots.toFinset) :
        0 ≤ ev (d β • β) := by
      rw [map_smul, smul_eq_mul]
      exact mul_nonneg (hd β (pres.finite_restrictedRoots.mem_toFinset.mp hβ)) (hp β hβ).le
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hz
    apply Finset.sum_eq_zero
    intro β hβ
    have hterm := hzero β hβ
    rw [map_smul, smul_eq_mul] at hterm
    rw [(mul_eq_zero.mp hterm).resolve_right (hp β hβ).ne', zero_smul]
  · intro h
    rw [h, map_zero]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- A smooth split-component character with tempered real part is unitary
exactly when its value at a contracting cocharacter point has norm one. -/
theorem norm_cocharacterPoints_eq_one_iff_isUnitary_of_mem_nonnegCone
    (c : cocharacterLattice A)
    (hc : SubgroupFunctor.range (r ≫ p) =
      Dynamic.unipotent (CommGroupScheme.groupHom c ≫ a ≫ l ≫ p))
    (χ : rationalPoints A.toGrp →* ℂˣ)
    (hχ : letI : IsAffine A.X.left := pres.isCompatible.splitComponent.isAffine
      letI : TopologicalSpace (rationalPoints A.toGrp) := rationalPointTopology F A.X
      IsOpen (χ.ker : Set (rationalPoints A.toGrp)))
    (hχcone : SplitTorus.normalizedRealPart pres.isCompatible.splitComponent.isCentralSplitTorus.1.1 χ
      ∈ pres.nonnegCone)
    (t : Fˣ) (ht : Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0)) :
    ‖(χ (CocharacterUniformizer.cocharacterPoints F A c t) : ℂ)‖ = 1 ↔
      ∀ y, ‖(χ y : ℂ)‖ = 1 := by
  have := pres.isCompatible.splitComponent.isAffine
  let : TopologicalSpace (rationalPoints A.toGrp) := rationalPointTopology F A.X
  let hA := pres.isCompatible.splitComponent.isCentralSplitTorus.1.1
  let x := SplitTorus.normalizedRealPart hA χ
  have hn : (fieldOrderUnits F t).toAdd ≠ 0 := by
    intro h
    have hlt := Langlands.Jacquet.residueNormalizedAbsoluteValue_lt_one_of_tendsto_pow ht
    rw [← fieldNormUnits_val, ← fieldNormUnits_rpow, h, Int.cast_zero, neg_zero,
      Real.rpow_zero] at hlt
    exact (lt_irrefl (1 : ℝ)) hlt
  constructor
  · intro h
    let b := CocharacterUniformizer.cocharacterPoints F A c t
    have hnorm : SplitTorus.characterNorm χ b = 1 := by
      apply Units.ext
      apply NNReal.eq
      exact h
    have hv := SplitTorus.pair_normalizedRealPart_valuation hA χ hχ b
    rw [SplitTorus.valuation_cocharacterPoints, hnorm, normLog_one] at hv
    have hv0 : ((fieldOrderUnits F t).toAdd : ℝ) * cocharacterEvaluation c x = 0 := by
      rw [show ((fieldOrderUnits F t).toAdd : ℝ) ⊗ₜ[ℤ] c =
        ((fieldOrderUnits F t).toAdd : ℝ) • ((1 : ℝ) ⊗ₜ[ℤ] c) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
        map_smul, smul_eq_mul] at hv
      exact hv
    have hzero := (mul_eq_zero.mp hv0).resolve_left (by exact_mod_cast hn)
    exact (SplitTorus.normalizedRealPart_eq_zero_iff hA χ hχ).mp
      ((pres.cocharacterEvaluation_eq_zero_iff_of_mem_nonnegCone hr c hc hχcone).mp hzero)
  · exact fun h => h _

end Langlands.GroupScheme.ParabolicRootPresentation
