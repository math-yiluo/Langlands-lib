import Langlands.Analysis.ConvergentPowerSeries.ClosedLinearRelations
import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicStalkTaylor
import Langlands.Cohomology.ArtinComparison.ComplexModuleAnalytification
import StacksFrontier.AlgebraicGeometry.Morphisms.Support.FiniteType

/-! # Closed relations among sections of a finite type holomorphic module -/

open AlgebraicGeometry CategoryTheory Opposite Set Topology TopologicalSpace
open Langlands.AlgebraicGeometry.PointManifold
open Langlands.Analysis.ConvergentPowerSeries
open scoped BigOperators

noncomputable section

namespace Langlands.Cohomology.ArtinComparison

variable {Y : Over (Spec (.of ℂ))} {d : ℕ} (c : PointChart Y d)
  {U : Opens (complexPoints Y)} {ι : Type*} [Fintype ι]
  (F : SheafOfModules.{0} (complexHolomorphicRings Y))

/-- Form the linear combination of a finite family of sections with scalar
coefficients realized as continuous functions. -/
def complexHolomorphicSectionCombination (s : ι → F.val.obj (op U))
    (a : ι → complexHolomorphicContinuousSections Y U) : F.val.obj (op U) :=
  letI : Module (complexHolomorphicSections Y U) (F.val.obj (op U)) :=
    (F.val.obj (op U)).isModule
  ∑ i, (complexHolomorphicContinuousSectionEquiv Y U).symm (a i) • s i

/-- In the compact-open topology on coefficient tuples, the relations among
a finite family of sections of a finite type holomorphic module form a closed set. -/
theorem isClosed_complexHolomorphicRelations [F.IsFiniteType]
    (hU : (U : Set _) ⊆ (complexPointChart c).source) (s : ι → F.val.obj (op U)) :
    IsClosed {a : ι → complexHolomorphicContinuousSections Y U |
      complexHolomorphicSectionCombination F s a = 0} := by
  let g := complexHolomorphicSectionCombination F s
  let S := (SheafOfModules.toSheaf (complexHolomorphicRings Y)).obj F
  let G (y : U) := (TopCat.Presheaf.germ (C := AddCommGrpCat) F.val.presheaf U y.1 y.2).hom
  have hg : {a | g a = 0} =
      ⋂ y : U, {a | G y (g a) = 0} := by
    ext a
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro ha y
      rw [ha]
      exact map_zero (G y)
    · intro ha
      apply TopCat.Presheaf.section_ext S U
      intro y hy
      exact (ha ⟨y, hy⟩).trans (map_zero (G ⟨y, hy⟩)).symm
  change IsClosed {a | g a = 0}
  rw [hg]
  apply isClosed_iInter
  intro y
  let R := (complexHolomorphicPresheaf Y).stalk y.1
  let M := TopCat.Presheaf.stalk F.val.presheaf y.1
  let A := convergentSubalgebra (Fin d)
  let E : R ≃+* A := complexHolomorphicStalkTaylor c (hU y.2)
  let : Module R M :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier F.val y.1
  let : Module.Finite R M := SheafOfModules.finite_stalk (complexHolomorphicSheaf Y) F y.1
  let : Module A M := Module.compHom M E.symm.toRingHom
  let τ : M →ₛₗ[E.toRingHom] M :=
    { toFun := id
      map_add' _ _ := rfl
      map_smul' r m := by
        change r • m = E.symm (E r) • m
        rw [E.symm_apply_apply] }
  let : Module.Finite A M := Module.Finite.of_surjective τ Function.surjective_id
  let L : (ι → A) →ₗ[A] M :=
    ∑ i, (LinearMap.proj i).smulRight (G y (s i))
  let T (a : ι → complexHolomorphicContinuousSections Y U) (i : ι) : A :=
    E ((complexHolomorphicPresheaf Y).germ U y.1 y.2
      ((complexHolomorphicContinuousSectionEquiv Y U).symm (a i)))
  have he (a : ι → complexHolomorphicContinuousSections Y U) :
      L (T a) = G y (g a) := by
    simp only [L, g, complexHolomorphicSectionCombination, LinearMap.sum_apply,
      LinearMap.smulRight_apply, LinearMap.proj_apply]
    erw [map_sum (G y)]
    refine Finset.sum_congr rfl fun i _ => ?_
    let b := (complexHolomorphicContinuousSectionEquiv Y U).symm (a i)
    let : Module (complexHolomorphicSections Y U) (F.val.obj (op U)) :=
      (F.val.obj (op U)).isModule
    change E.symm (E ((complexHolomorphicPresheaf Y).germ U y.1 y.2 b)) •
      G y (s i) = G y (b • s i)
    rw [E.symm_apply_apply]
    exact (PresheafOfModules.germ_smul (R := complexHolomorphicPresheaf Y)
      F.val y.1 U y.2 b (s i)).symm
  simpa only [he] using isClosed_linearRelation_of_continuous_coeff L T
    (fun i α => (continuous_complexHolomorphicStalkTaylorCoeff c hU y.2 α).comp
      (continuous_apply i))

end Langlands.Cohomology.ArtinComparison
