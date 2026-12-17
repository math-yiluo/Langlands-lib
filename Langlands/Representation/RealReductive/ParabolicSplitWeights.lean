import Langlands.Representation.RealReductive.ParabolicSplitFiltration
import Langlands.Representation.RealReductive.Vogan.RealParabolicSubquotient

/-! # Simultaneous split eigenspaces as zero Levi modules -/

noncomputable section
set_option autoImplicit false
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair Langlands.Automorphic
open scoped TensorProduct
open private isGKModule_restrict from
  Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthReductionProof
open private bracket_zeroLevi from
  Langlands.Representation.RealReductive.Vogan.RealParabolicSubquotient
namespace Langlands.RealReductive.ParabolicPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w t

section Coordinates
variable {V : Type w} [AddCommGroup V] [Module ℂ V] {ι : Type t} [DecidableEq ι]
  {S : ι → Submodule ℂ V} (hs : DirectSum.IsInternal S)

private def coord (i : ι) : V →ₗ[ℂ] S i :=
  (DirectSum.component ℂ ι (fun j => S j) i).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap S) hs).symm.toLinearMap

private theorem coord_mem (i : ι) {x : V} (hx : x ∈ S i) :
    (coord hs i x : V) = x := congrArg Subtype.val (hs.ofBijective_coeLinearMap_of_mem hx)

private theorem coord_ne (i j : ι) (h : i ≠ j) {x : V} (hx : x ∈ S j) :
    coord hs i x = 0 := hs.ofBijective_coeLinearMap_of_mem_ne h.symm hx

private theorem sum_coord [Fintype ι] (x : V) : ∑ i, (coord hs i x : V) = x := by
  have hx : x ∈ ⨆ i, S i := hs.submodule_iSup_eq_top.symm ▸ Submodule.mem_top
  refine Submodule.iSup_induction (motive := fun y => ∑ i, (coord hs i y : V) = y) _ hx ?_ ?_ ?_
  · intro j y hy
    rw [Finset.sum_eq_single j]
    · exact coord_mem hs j hy
    · intro i _ h
      rw [coord_ne hs i j h hy, Submodule.coe_zero]
    · simp
  · simp
  · intro y z hy hz
    simp only [map_add, Submodule.coe_add, Finset.sum_add_distrib, hy, hz]

private theorem coord_comm (i : ι) (T : Module.End ℂ V)
    (hT : ∀ j y, y ∈ S j → T y ∈ S j) (x : V) :
    (coord hs i (T x) : V) = T (coord hs i x) := by
  have hx : x ∈ ⨆ i, S i := hs.submodule_iSup_eq_top.symm ▸ Submodule.mem_top
  refine Submodule.iSup_induction (motive := fun y =>
    (coord hs i (T y) : V) = T (coord hs i y)) _ hx ?_ ?_ ?_
  · intro j y hy
    by_cases h : i = j
    · subst j
      rw [coord_mem hs i (hT i y hy), coord_mem hs i hy]
    · rw [coord_ne hs i j h (hT j y hy), coord_ne hs i j h hy, Submodule.coe_zero,
        map_zero]
  · simp
  · intro y z hy hz
    rw [map_add, map_add, map_add, Submodule.coe_add, Submodule.coe_add, map_add, hy, hz]
end Coordinates

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : ParabolicPair R)
  (W : ModuleRep.{v,u,w} P.realParabolicPair)

/-- Simultaneous eigenspace of the real split directions for a complex parameter. -/
def splitWeightSpace (μ : P.ComplexDual) : Submodule ℂ W.Space :=
  ⨅ H, (W.lieAction (P.realParabolicSplitVector H)).eigenspace (μ H)

theorem mem_splitWeightSpace {μ : P.ComplexDual} {x : W.Space} :
    x ∈ P.splitWeightSpace W μ ↔
      ∀ H, W.lieAction (P.realParabolicSplitVector H) x = μ H • x := by
  simp only [splitWeightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

theorem iSupIndep_splitWeightSpace : iSupIndep (P.splitWeightSpace W) := by
  have h := iSupIndep.iInf (κ := fun _ : P.splitPart => ℂ)
    (fun H => (W.lieAction (P.realParabolicSplitVector H)).eigenspace)
    (fun _ => Module.End.eigenspaces_iSupIndep _)
  exact h.comp (show Function.Injective (fun μ : P.ComplexDual => fun H => μ H) from
    fun _ _ h => DFunLike.ext _ _ (congrFun h))

/-- Split characters occurring on nonzero vectors. -/
abbrev SplitWeight := {μ : P.ComplexDual // P.splitWeightSpace W μ ≠ ⊥}

instance [FiniteDimensional ℂ W.Space] : Fintype (P.SplitWeight W) :=
  (Submodule.finite_ne_bot_of_iSupIndep (P.iSupIndep_splitWeightSpace W)).fintype

private theorem splitWeightSpace_stable (μ : P.ComplexDual) :
    PlaceComponent.IsStable W.groupAction (W.lieAction.comp P.complexParabolicZeroLeviInclusion)
      (P.splitWeightSpace W μ) := by
  constructor
  · intro k x hx
    apply (P.mem_splitWeightSpace W).mpr
    intro H
    have h := W.isGKModule.2.2.2 k (P.realParabolicSplitVector H) x
    change _ = W.lieAction (P.realParabolicAdjoint k (P.realParabolicSplitVector H)) _ at h
    rw [P.realParabolicAdjoint_split, (P.mem_splitWeightSpace W).mp hx H, map_smul] at h
    exact h.symm
  · intro X x hx
    apply (P.mem_splitWeightSpace W).mpr
    intro H
    have hB : ⁅P.realParabolicSplitVector H, P.complexParabolicZeroLeviInclusion X⁆ = 0 := by
      induction X using TensorProduct.inductionOn with
      | tmul z Z =>
        rw [← one_mul z, mul_comm, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul,
          lie_smul, bracket_zeroLevi, smul_zero]
      | add Y Z hY hZ => rw [map_add, lie_add, hY, hZ, add_zero]
    have hc : W.lieAction (P.realParabolicSplitVector H) *
        W.lieAction (P.complexParabolicZeroLeviInclusion X) =
        W.lieAction (P.complexParabolicZeroLeviInclusion X) *
        W.lieAction (P.realParabolicSplitVector H) := by
      apply sub_eq_zero.mp
      rw [← Ring.lie_def, ← LieHom.map_lie, hB, map_zero]
    have h := DFunLike.congr_fun hc x
    rw [Module.End.mul_apply, Module.End.mul_apply, (P.mem_splitWeightSpace W).mp hx H,
      map_smul] at h
    exact h

/-- Zero Levi module carried by one simultaneous eigenspace. -/
def splitWeightModule (μ : P.ComplexDual) : ModuleRep.{v,u,w} P.zeroLevi.harishChandraPair where
  Space := P.splitWeightSpace W μ
  groupAction := PlaceComponent.restrictCompact (P.splitWeightSpace_stable W μ)
  lieAction := PlaceComponent.restrictLie (P.splitWeightSpace_stable W μ)
  isGKModule := by
    apply isGKModule_restrict P.zeroLevi.harishChandraPair (P.splitWeightSpace_stable W μ)
    refine ⟨W.isGKModule.1, W.isGKModule.2.1, ?_, ?_⟩
    · intro γ X hγ
      exact W.isGKModule.2.2.1 γ _ ⟨X, hγ, rfl⟩
    · intro k X x
      have h := W.isGKModule.2.2.2 k (P.complexParabolicZeroLeviInclusion X) x
      change _ = W.lieAction (P.realParabolicAdjoint k (P.complexParabolicZeroLeviInclusion X)) _ at h
      rw [P.realParabolicAdjoint_zeroLeviInclusion] at h
      exact h

/-- When the joint eigenspaces span, their projections give a splitting with
exactly the occurring characters as indices. -/
def splitWeightDecomposition [FiniteDimensional ℂ W.Space]
    (h : ⨆ μ, P.splitWeightSpace W μ = ⊤) :
    P.SplitWeightDecomposition W (P.SplitWeight W) := by
  classical
  let S := fun i : P.SplitWeight W => P.splitWeightSpace W i.val
  have hs : DirectSum.IsInternal S := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      ((P.iSupIndep_splitWeightSpace W).comp Subtype.val_injective) ?_
    apply top_unique
    rw [← h]
    apply iSup_le
    intro μ
    by_cases hμ : P.splitWeightSpace W μ = ⊥
    · rw [hμ]
      exact bot_le
    · exact le_iSup S ⟨μ, hμ⟩
  refine {
    weight := Subtype.val
    layer := fun i => P.splitWeightModule W i.val
    proj := coord hs
    incl := fun i => (S i).subtype
    sum := sum_coord hs
    same := fun i y => hs.ofBijective_coeLinearMap_same y
    other := fun i j hij y => hs.ofBijective_coeLinearMap_of_ne hij.symm y
    compact := ?_
    levi := ?_
    split := ?_ }
  · intro i k x
    exact Subtype.ext (coord_comm hs i (W.groupAction k)
      (fun j => (P.splitWeightSpace_stable W j.val).1 k) x)
  · intro i X x
    exact Subtype.ext (coord_comm hs i
      (W.lieAction (P.complexParabolicZeroLeviInclusion (1 ⊗ₜ[ℝ] X)))
      (fun j => (P.splitWeightSpace_stable W j.val).2 (1 ⊗ₜ[ℝ] X)) x)
  · intro i H x
    have hT (j : P.SplitWeight W) (y : W.Space) (hy : y ∈ S j) :
        W.lieAction (P.realParabolicSplitVector H) y ∈ S j := by
      rw [(P.mem_splitWeightSpace W).mp hy H]
      exact (S j).smul_mem _ hy
    exact Subtype.ext ((coord_comm hs i _ hT x).trans
      ((P.mem_splitWeightSpace W).mp (coord hs i x).prop H))

end Langlands.RealReductive.ParabolicPair
