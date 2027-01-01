import Langlands.GroupScheme.IntegralModel.BaseChangePoints
import Langlands.GroupScheme.IntegralModel.CongruenceTower
import Langlands.GroupScheme.Lie.KernelBaseChangeSpan
import Langlands.Global.LocalModularCharacter.ChartLie

/-! # Congruence tests using the coordinates of a single arithmetic model -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace Langlands.GroupScheme.IntegralModel

variable {R F : Type u} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  {G : GroupScheme (Spec (CommRingCat.of F))} (M : IntegralModel R F G)

private instance : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom

theorem exists_modelTests [LocallyOfFiniteType M.group.X.hom] :
    ∃ (m : ℕ) (c : Fin m → AffineCoordinateRing R M.group.X),
      Algebra.adjoin R (Set.range c) = ⊤ := by
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType R (AffineCoordinateRing R M.group.X)).out
  exact ⟨s.card, fun i => s.equivFin.symm i, by
    rw [show Set.range (fun i => (s.equivFin.symm i).val) = (s : Set _) from
      Set.ext fun x => ⟨by rintro ⟨i,rfl⟩; exact (s.equivFin.symm i).property,
        fun h => ⟨s.equivFin ⟨x,h⟩, by simp⟩⟩]; exact hs⟩

section Local

variable (A L : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] [Field L]
  [Algebra R A] [Algebra A L] [IsFractionRing A L]
  [Algebra F L] [Algebra R L] [IsScalarTower R A L] [IsScalarTower R F L]

private theorem reductionAt_project_eq_iff (n : ℕ+) (x y : (M.baseChange A L).integralSections) :
    (M.baseChange A L).reductionAt n x = (M.baseChange A L).reductionAt n y ↔
      (M.baseChangeSectionsEquiv A L x).changeRing (IsScalarTower.toAlgHom R A (congruenceRing A n)) =
        (M.baseChangeSectionsEquiv A L y).changeRing (IsScalarTower.toAlgHom R A (congruenceRing A n)) := by
  have he (s : (M.baseChange A L).integralSections) :
      ((M.baseChange A L).reductionAt n s).left ≫
        pullback.fst (M.baseChange A L).group.X.hom (congruenceBaseMap A n) ≫
        pullback.fst M.group.X.hom (Spec.algebraMap R A) =
      ((M.baseChangeSectionsEquiv A L s).changeRing
        (IsScalarTower.toAlgHom R A (congruenceRing A n))).left := by
    rw [reductionAt_left, pullback.lift_fst_assoc]
    change _ = congruenceBaseMap A n ≫ (M.baseChangeSectionsEquiv A L s).left
    rw [baseChangeSectionsEquiv_left, Category.assoc]
  constructor
  · intro h
    apply Over.OverMorphism.ext
    rw [← he, ← he, h]
  · intro h
    have hh := congrArg (fun s => s.left) h
    rw [← he, ← he, ← Category.assoc, ← Category.assoc] at hh
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · exact hh
      · simp only [reductionAt_left, pullback.lift_fst, Category.assoc]
        change congruenceBaseMap A n ≫ x.left ≫ (M.baseChange A L).group.X.hom =
          congruenceBaseMap A n ≫ y.left ≫ (M.baseChange A L).group.X.hom
        rw [x.w,y.w]
    · simp [reductionAt_left]

/-- Test congruence on the original generators, even after extending the integral base. -/
theorem reductionAt_eq_iff_original_coordinates {m : ℕ} (c : Fin m → AffineCoordinateRing R M.group.X)
    (hc : Algebra.adjoin R (Set.range c) = ⊤) (n : ℕ+) (x y : (M.baseChange A L).integralSections) :
    (M.baseChange A L).reductionAt n x = (M.baseChange A L).reductionAt n y ↔
      ∀ i, affineSchemePointEquiv R M.group.X A (M.baseChangeSectionsEquiv A L x) (c i) -
        affineSchemePointEquiv R M.group.X A (M.baseChangeSectionsEquiv A L y) (c i) ∈
          (IsLocalRing.maximalIdeal A) ^ (n : ℕ) := by
  rw [reductionAt_project_eq_iff, ← (affineSchemePointEquiv R M.group.X (congruenceRing A n)).injective.eq_iff,
    affineSchemePointEquiv_changeRing, affineSchemePointEquiv_changeRing]
  constructor
  · intro h i
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
      (congrArg (fun p : AlgPoint R (AffineCoordinateRing R M.group.X) (congruenceRing A n) => p (c i)) h)
  · intro h
    apply AlgPoint.ext
    let f := fun s => (IsScalarTower.toAlgHom R A (congruenceRing A n)).comp
      (affineSchemePointEquiv R M.group.X A (M.baseChangeSectionsEquiv A L s)).toAlgHom
    have he : f x = f y := by
      apply AlgHom.ext_of_adjoin_eq_top hc
      rintro a ⟨i,rfl⟩
      exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (h i)
    exact fun a => AlgHom.congr_fun he a

omit [IsLocalRing A] in
theorem evaluation_original_coordinates (x : (M.baseChange A L).integralSections)
    (a : AffineCoordinateRing R M.group.X) :
    G.affinePointEvaluation (CommAlgCat.of F L) ((M.baseChange A L).coefficientPointMap F L x)
      (M.genericCoordinate a) =
    algebraMap A L (affineSchemePointEquiv R M.group.X A (M.baseChangeSectionsEquiv A L x) a) := by
  rw [← genericModelPointEquiv_evaluation, genericModelPointEquiv_coefficientPointMap,
    affineSchemePointEquiv_changeRing]
  rfl

end Local

/-- Original model generators still separate coefficient points on the generic group. -/
theorem genericCoordinate_ext {m : ℕ} (c : Fin m → AffineCoordinateRing R M.group.X)
    (hc : Algebra.adjoin R (Set.range c) = ⊤) (L : Type u) [CommRing L] [Algebra F L]
    (x y : Lie.AffinePoints G L)
    (h : ∀ i, G.affinePointEvaluation (CommAlgCat.of F L) x (M.genericCoordinate (c i)) =
      G.affinePointEvaluation (CommAlgCat.of F L) y (M.genericCoordinate (c i))) : x = y := by
  let : Algebra R L := ((algebraMap F L).comp (algebraMap R F)).toAlgebra
  let : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply (M.genericModelPointEquiv L).injective
  apply (affineSchemePointEquiv R M.group.X L).injective
  have he : (affineSchemePointEquiv R M.group.X L (M.genericModelPointEquiv L x)).toAlgHom =
      (affineSchemePointEquiv R M.group.X L (M.genericModelPointEquiv L y)).toAlgHom := by
    apply AlgHom.ext_of_adjoin_eq_top hc
    rintro a ⟨i,rfl⟩
    have hi := h i
    rw [← genericModelPointEquiv_evaluation M L, ← genericModelPointEquiv_evaluation M L] at hi
    exact hi
  exact AlgPoint.ext fun a => AlgHom.congr_fun he a

open Langlands.Global.LocalModularCharacter

variable [IsAffine G.X.left] [IsAffineHom G.X.hom]

attribute [local instance] chartLieKernelCommGroup chartLieKernelModule

theorem genericCoordinate_tangent_injective {m : ℕ} (c : Fin m → AffineCoordinateRing R M.group.X)
    (hc : Algebra.adjoin R (Set.range c) = ⊤) :
    Function.Injective (kernelCoordinateMap G (K := F) (M.genericCoordinate ∘ c)) := by
  intro x y he
  apply Additive.toMul.injective
  apply Subtype.ext
  apply M.genericCoordinate_ext c hc
  intro i
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [← affinePointEvaluation_reduction, ← affinePointEvaluation_reduction,
      x.toMul.property, y.toMul.property]
  · simpa only [kernelCoordinateMap_apply, Function.comp_apply] using congrFun he i

variable [LocallyOfFiniteType G.X.hom]

omit [IsAffine G.X.left] in
theorem genericCoordinate_tangent_baseChange {d : ℕ}
    (b : Module.Basis (Fin d) F (Additive (lieKernel G F))) (i : Fin d)
    (L : Type u) [Field L] [Algebra F L] (a : AffineCoordinateRing R M.group.X) :
    (G.affinePointEvaluation (CommAlgCat.of F (DualNumber L))
      (Lie.kernelBaseChangeBasis G L b i).toMul.val (M.genericCoordinate a)).snd =
    algebraMap F L ((G.affinePointEvaluation (CommAlgCat.of F (DualNumber F))
      (b i).toMul.val (M.genericCoordinate a)).snd) := by
  rw [Lie.kernelBaseChangeBasis_apply]
  change (G.affinePointEvaluation (CommAlgCat.of F (DualNumber L))
    (Lie.affineMap G (GeneralLinear.DualNumber.coefficientAlgMap (Algebra.ofId F L))
      (b i).toMul.val) _).snd = _
  rw [affinePointEvaluation_affineMap]
  rfl

end Langlands.GroupScheme.IntegralModel
