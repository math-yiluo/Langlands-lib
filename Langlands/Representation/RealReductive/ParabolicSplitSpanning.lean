import Langlands.Algebra.HarishChandra.RootKernelEigenvector
import Langlands.Representation.RealReductive.ParabolicSplitWeights
import Langlands.Representation.RealReductive.RealParabolicCenterProjectionFinite
import Langlands.Representation.RealReductive.FiniteDimensionalHarishChandraAction
import Langlands.Representation.RealReductive.GKModuleMaximalQuotient

/-! # Spanning by split weights in a finite irreducible translation factor -/

noncomputable section
set_option autoImplicit false
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.Algebra.HarishChandra
open scoped TensorProduct
open private bracket_split from
  Langlands.Representation.RealReductive.Vogan.RealParabolicSubquotient
open private rootInLie iSup_rootInLie_eq adjoint_tmul_of_rootSpace from
  Langlands.Representation.RealReductive.RealParabolicCenterProjectionFinite
namespace Langlands.RealReductive.ParabolicPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : ParabolicPair R)
  (X : GKModule.{u,v,max u v w} R)

local notation "W" => P.realParabolicTensorFactor X.toPairModule

private theorem exists_splitWeightVector [FiniteDimensional ℂ X.Space] [Nontrivial X.Space] :
    ∃ (μ : P.ComplexDual) (x : X.Space), x ≠ 0 ∧ x ∈ P.splitWeightSpace W μ := by
  let T := fun H => (W).lieAction (P.realParabolicSplitVector H)
  have hc (H J : P.splitPart) : Commute (T H) (T J) := by
    apply sub_eq_zero.mp
    dsimp only [T]
    rw [← Ring.lie_def, ← LieHom.map_lie, bracket_split, map_zero]
  obtain ⟨x, hx, h⟩ := exists_common_eigenvector_of_finrank_eq _ X.Space T hc rfl
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  let e : R.complexLieAlgebra →ₗ[ℂ] ℂ := φ ∘ₗ (LinearMap.applyₗ x) ∘ₗ X.lieAction.toLinearMap
  let μ : P.ComplexDual := (e.restrictScalars ℝ) ∘ₗ (TensorProduct.mk ℝ ℂ R.lieAlgebra 1) ∘ₗ
    P.splitLieMap
  refine ⟨μ, x, hx, (P.mem_splitWeightSpace W).mpr ?_⟩
  intro H
  obtain ⟨z, hz⟩ := h H
  have hμ : μ H = z := by
    change φ (T H x) = z
    rw [hz, map_smul, hφ, smul_eq_mul, mul_one]
  rw [hμ]
  exact hz

/-- A restricted root operator shifts the joint split weight by its root. -/
theorem tmul_mem_splitWeightSpace_add (α : Module.Dual ℝ P.splitPart) {Y : R.lieAlgebra}
    (hY : (Y : A) ∈ P.rootSpace α) (c : ℂ) {μ : P.ComplexDual} {x : X.Space}
    (hx : x ∈ P.splitWeightSpace W μ) :
    X.lieAction (c ⊗ₜ[ℝ] Y) x ∈ P.splitWeightSpace W (ComplexDual.ofReal P α + μ) := by
  apply (P.mem_splitWeightSpace W).mpr
  intro H
  have h := congrArg (fun a => X.lieAction a x)
    (adjoint_tmul_of_rootSpace P H α (Y := Y) hY c)
  have hx' : X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H) x = μ H • x :=
    (P.mem_splitWeightSpace W).mp hx H
  rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, hx', map_smul, map_smul, LinearMap.smul_apply] at h
  change X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H) _ =
    ((α H : ℂ) + μ H) • X.lieAction (c ⊗ₜ[ℝ] Y) x
  rw [add_smul]
  exact sub_eq_iff_eq_add.mp h

private theorem splitWeightSpan_stable (Z : R.complexLieAlgebra) (x : X.Space)
    (hx : x ∈ ⨆ μ, P.splitWeightSpace W μ) :
    X.lieAction Z x ∈ ⨆ μ, P.splitWeightSpace W μ := by
  let S : Submodule ℂ X.Space := ⨆ μ, P.splitWeightSpace W μ
  have hspan : (⨆ α : Module.Dual ℝ P.splitPart, rootInLie P α) = ⊤ := by
    have he := iSup_rootInLie_eq P (id : Module.Dual ℝ P.splitPart → Module.Dual ℝ P.splitPart)
    rw [show (⨆ α : Module.Dual ℝ P.splitPart, rootInLie P α) =
        (⨆ α : Module.Dual ℝ P.splitPart, P.rootSpace α).comap R.lieAlgebra.toSubmodule.subtype
      from he, parabolicRootSpaceSpan P]
    exact Submodule.comap_subtype_self _
  change X.lieAction Z x ∈ S
  induction Z using TensorProduct.inductionOn with
  | tmul c Y =>
    have hY : Y ∈ ⨆ α : Module.Dual ℝ P.splitPart, rootInLie P α :=
      hspan.symm ▸ Submodule.mem_top
    refine Submodule.iSup_induction (motive := fun T => X.lieAction (c ⊗ₜ[ℝ] T) x ∈ S)
      _ hY ?_ ?_ ?_
    · intro α T hT
      refine Submodule.iSup_induction (motive := fun y => X.lieAction (c ⊗ₜ[ℝ] T) y ∈ S)
        _ hx ?_ ?_ ?_
      · intro μ y hy
        exact Submodule.mem_iSup_of_mem (ComplexDual.ofReal P α + μ)
          (P.tmul_mem_splitWeightSpace_add X α (Y := T) hT c hy)
      · rw [map_zero]
        exact S.zero_mem
      · intro y z hy hz
        rw [map_add]
        exact S.add_mem hy hz
    · rw [TensorProduct.tmul_zero, map_zero, LinearMap.zero_apply]
      exact S.zero_mem
    · intro T U hT hU
      rw [TensorProduct.tmul_add, map_add, LinearMap.add_apply]
      exact S.add_mem hT hU
  | add Z T hZ hT =>
    rw [map_add, LinearMap.add_apply]
    exact S.add_mem hZ hT

/-- If every nonzero vector is cyclic for the Lie action, joint split
weight vectors span the parabolic restriction of a finite module. -/
theorem iSup_splitWeightSpace_eq_top_of_cyclic [FiniteDimensional ℂ X.Space]
    (hc : ∀ x : X.Space, x ≠ 0 → cyclicLieSubmodule X.lieAction x = ⊤) :
    ⨆ μ, P.splitWeightSpace W μ = ⊤ := by
  rcases subsingleton_or_nontrivial X.Space with hs | hs
  · exact top_unique fun x _ => (Subsingleton.elim (0 : X.Space) x) ▸ Submodule.zero_mem _
  obtain ⟨μ, x, hx, hw⟩ := P.exists_splitWeightVector X
  apply top_unique
  rw [← hc x hx]
  rintro _ ⟨a, rfl⟩
  exact X.lift_apply_mem_of_lieStable _ (P.splitWeightSpan_stable X) a
    (Submodule.mem_iSup_of_mem μ hw)

/-- The parabolic restriction of a finite irreducible Hilbert factor on a
connected group is spanned by its joint split eigenspaces. -/
theorem iSup_splitWeightSpace_eq_top [ConnectedSpace G]
    (F : HilbertRepresentation.{v,max u v w} G) [FiniteDimensional ℂ F.Space]
    (hi : F.IsIrreducible) :
    ⨆ μ, P.splitWeightSpace (P.realParabolicTensorFactor (hilbertGKModule R F).toPairModule) μ = ⊤ := by
  let : FiniteDimensional ℂ (hilbertGKModule R F).Space :=
    (R.finiteDimensionalHarishChandraEquiv F).symm.finiteDimensional
  exact P.iSup_splitWeightSpace_eq_top_of_cyclic (hilbertGKModule R F) fun _ hx =>
    RealReductiveGroup.finiteDimensionalCyclicLieSubmodule_eq_top hi
      (isHarishChandraModuleOf_harishChandra R F.toFrechet) hx

variable [ConnectedSpace G] (F : HilbertRepresentation.{v,max u v w} G)
  [FiniteDimensional ℂ F.Space] (hi : F.IsIrreducible)
  (σ : HilbertRepresentation.{v,max u v w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

local notation "E" => P.realParabolicTensorFactor (GKModule.toPairModule (hilbertGKModule R F))

/-- The split weight filtration of the full tensor coefficient of normalized induction. -/
def inducingTensorFiltration :
    P.CoefficientFiltration (P.inducingTensor (hilbertGKModule R F).toPairModule σ ν)
      (P.SplitWeight E) := by
  let : FiniteDimensional ℂ (E).Space :=
    (R.finiteDimensionalHarishChandraEquiv F).symm.finiteDimensional
  exact (P.splitWeightDecomposition E (P.iSup_splitWeightSpace_eq_top F hi)).filtration.tensorLeft
    (realParabolicInducingHC.{u,v,max u w} P σ) ν

theorem inducingTensorFiltration_parameter (i : P.SplitWeight E) :
    (P.inducingTensorFiltration F hi σ ν).parameter i = ν + i.val := by
  change ν + (i.val - ComplexDual.ofReal P P.rho) + ComplexDual.ofReal P P.rho = _
  rw [add_assoc, sub_add_cancel]

theorem inducingTensorFiltration_lift (i : P.SplitWeight E)
    (y : ((P.inducingTensorFiltration F hi σ ν).layer i).Space) :
    ∃ x ∈ (P.inducingTensorFiltration F hi σ ν).level i,
      (P.inducingTensorFiltration F hi σ ν).proj i x = y := by
  let : FiniteDimensional ℂ (E).Space :=
    (R.finiteDimensionalHarishChandraEquiv F).symm.finiteDimensional
  let D := P.splitWeightDecomposition E (P.iSup_splitWeightSpace_eq_top F hi)
  exact D.filtration.tensorLeft_lift (realParabolicInducingHC.{u,v,max u w} P σ) ν i (D.filtration_lift i) y

end Langlands.RealReductive.ParabolicPair
