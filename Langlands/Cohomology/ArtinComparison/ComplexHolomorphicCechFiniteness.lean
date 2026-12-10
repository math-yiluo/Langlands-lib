import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicCechRefinement
import Langlands.Cohomology.CompactHomologyFiniteness

/-! # Finiteness from nested acyclic holomorphic covers -/

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open Langlands.AlgebraicGeometry.PointManifold Langlands.Cohomology.SiteCech

noncomputable section

namespace Langlands.Cohomology.ArtinComparison.ComplexHolomorphicSectionFamily

variable {Y : Over (Spec (.of ℂ))}
  {F : SheafOfModules.{0} (complexHolomorphicRings Y)}
  (G : ComplexHolomorphicSectionFamily F)
  {k : ℕ} (U V : Fin k → Opens (complexPoints Y))
  (hU : ∀ x : complexPoints Y, ∃ i, x ∈ U i)
  (hV : ∀ x : complexPoints Y, ∃ i, x ∈ V i)
  (hUV : ∀ i, U i ≤ V i)
  (hGU : G.CechSurjective U hU) (hGV : G.CechSurjective V hV)

set_option hygiene false in
local notation "Pᵤ" => finiteOpenCoverCechPresentation U hU
set_option hygiene false in
local notation "Pᵥ" => finiteOpenCoverCechPresentation V hV
set_option hygiene false in
local notation "B" => Functor.obj (complexAnalyticModuleToComplexSheaf Y) F

set_option maxHeartbeats 800000 in
include G hUV hGU hGV in
/-- Nested acyclic covers with compact quotient restrictions give finite-dimensional
cohomology of the holomorphic module. -/
theorem finite_cohomology_of_nested_covers [F.IsFiniteType]
    (hVacyclic : ComplexDerivedComparison.TermAcyclic (finiteOpenCoverCochains V hV ℂ) B)
    (hUacyclic : ComplexDerivedComparison.TermAcyclic (finiteOpenCoverCochains U hU ℂ) B)
    {d : ∀ n, Fin ((Pᵤ).size n) → ℕ} (c : ∀ n i, PointChart Y (d n i))
    (hchart : ∀ n i, ((Pᵥ).index n i : Set (complexPoints Y)) ⊆ (complexPointChart (c n i)).source)
    (hK : ∀ n i, IsCompact (closure ((Pᵤ).index n i : Set (complexPoints Y))))
    (hKV : ∀ n i, closure ((Pᵤ).index n i : Set (complexPoints Y)) ⊆
      ((Pᵥ).index n i : Set (complexPoints Y))) (n : ℕ) :
    Module.Finite ℂ ((complexAnalyticModuleCohomology Y n).obj F : Type) := by
  let shape := ComplexShape.up ℕ
  let Q := HomologicalComplex.shortComplexFunctor (ModuleCat ℂ) shape n
  let K := G.cechComplex V hV hGV
  let L := G.cechComplex U hU hGU
  let S := Q.obj K
  let T := Q.obj L
  let φ : S ⟶ T := Q.map (G.cechRestriction U V hU hV hUV hGU hGV)
  let : IsIso (ShortComplex.homologyMap φ) :=
    G.isIso_homologyMap_cechRestriction U V hU hV hUV hGU hGV n hVacyclic hUacyclic

  have hCompleteV (q : ℕ) := G.cechTerm_complete V hV q (c q) (hchart q)
  have hCompleteU (q : ℕ) := G.cechTerm_complete U hU q (c q) fun i =>
    Set.Subset.trans (leOfHom (openTupleRefinement U V hU hV hUV q i)) (hchart q i)
  let : UniformSpace S.X₂ := show UniformSpace (G.CechTerm V hV n) from inferInstance
  let : IsUniformAddGroup S.X₂ := show IsUniformAddGroup (G.CechTerm V hV n) from inferInstance
  let : T2Space S.X₂ := (hCompleteV n).1
  let : FirstCountableTopology S.X₂ := (hCompleteV n).2.1
  let : CompleteSpace S.X₂ := (hCompleteV n).2.2
  let : Module ℝ S.X₂ := show Module ℝ (G.CechTerm V hV n) from inferInstance
  let : IsScalarTower ℝ ℂ S.X₂ := show IsScalarTower ℝ ℂ (G.CechTerm V hV n) from inferInstance
  let : ContinuousSMul ℝ S.X₂ := show ContinuousSMul ℝ (G.CechTerm V hV n) from inferInstance
  let : LocallyConvexSpace ℝ S.X₂ := show LocallyConvexSpace ℝ (G.CechTerm V hV n) from inferInstance
  let : ContinuousConstSMul ℂ S.X₂ := show ContinuousConstSMul ℂ (G.CechTerm V hV n) from inferInstance

  let : UniformSpace T.X₁ := show UniformSpace (G.CechTerm U hU (shape.prev n)) from inferInstance
  let : IsUniformAddGroup T.X₁ :=
    show IsUniformAddGroup (G.CechTerm U hU (shape.prev n)) from inferInstance
  let : T2Space T.X₁ := (hCompleteU (shape.prev n)).1
  let : FirstCountableTopology T.X₁ := (hCompleteU (shape.prev n)).2.1
  let : CompleteSpace T.X₁ := (hCompleteU (shape.prev n)).2.2
  let : Module ℝ T.X₁ := show Module ℝ (G.CechTerm U hU (shape.prev n)) from inferInstance
  let : IsScalarTower ℝ ℂ T.X₁ :=
    show IsScalarTower ℝ ℂ (G.CechTerm U hU (shape.prev n)) from inferInstance
  let : ContinuousSMul ℝ T.X₁ :=
    show ContinuousSMul ℝ (G.CechTerm U hU (shape.prev n)) from inferInstance
  let : LocallyConvexSpace ℝ T.X₁ :=
    show LocallyConvexSpace ℝ (G.CechTerm U hU (shape.prev n)) from inferInstance

  let : UniformSpace T.X₂ := show UniformSpace (G.CechTerm U hU n) from inferInstance
  let : IsUniformAddGroup T.X₂ := show IsUniformAddGroup (G.CechTerm U hU n) from inferInstance
  let : T2Space T.X₂ := (hCompleteU n).1
  let : FirstCountableTopology T.X₂ := (hCompleteU n).2.1
  let : CompleteSpace T.X₂ := (hCompleteU n).2.2
  let : Module ℝ T.X₂ := show Module ℝ (G.CechTerm U hU n) from inferInstance
  let : IsScalarTower ℝ ℂ T.X₂ := show IsScalarTower ℝ ℂ (G.CechTerm U hU n) from inferInstance
  let : ContinuousSMul ℝ T.X₂ := show ContinuousSMul ℝ (G.CechTerm U hU n) from inferInstance
  let : ContinuousSMul ℂ T.X₂ := show ContinuousSMul ℂ (G.CechTerm U hU n) from inferInstance

  let : TopologicalSpace S.X₃ :=
    show TopologicalSpace (G.CechTerm V hV (shape.next n)) from inferInstance
  let : T1Space S.X₃ := @T2Space.t1Space _ _ (hCompleteV (shape.next n)).1
  let : TopologicalSpace T.X₃ :=
    show TopologicalSpace (G.CechTerm U hU (shape.next n)) from inferInstance
  let : T1Space T.X₃ := @T2Space.t1Space _ _ (hCompleteU (shape.next n)).1

  let H := HomologicalComplex.homologyFunctor (ModuleCat ℂ) shape n
  let : Module.Finite ℂ (H.obj L : Type) :=
    finite_homology_of_compact_middle φ
      (G.continuous_cechComplex_d V hV hGV n (shape.next n))
      (G.continuous_cechComplex_d U hU hGU (shape.prev n) n)
      (G.continuous_cechComplex_d U hU hGU n (shape.next n))
      (G.isCompactOperator_cechRestriction U V hU hV hUV hGU hGV n (c n) (hchart n) (hK n) (hKV n))
  let e := H.mapIso (G.cechComplexIso U hU hGU)
  let e' := (finiteOpenCoverCohomologyIso U hU ℂ n).app ⟨B, hUacyclic⟩
  exact Module.Finite.equiv (e ≪≫ e').toLinearEquiv

end Langlands.Cohomology.ArtinComparison.ComplexHolomorphicSectionFamily
