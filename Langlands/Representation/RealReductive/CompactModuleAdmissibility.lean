import Langlands.Representation.RealReductive.Vogan.CompactTypes
import Langlands.Representation.RealReductive.KTypeDifferential
import Langlands.Representation.Archimedean.GKModulePi
import Langlands.Representation.Archimedean.GKModuleTransport

/-! # Testing admissibility on modules of the compact pair -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean HarishChandraPair
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {V : Type w} [AddCommGroup V] [Module ℂ V]
  {σ : Representation ℂ R.maximalCompact V} {δ : R.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- The restriction of both actions to a finite-dimensional invariant subspace. -/
def compactSubmodule (h : R.compactPair.IsGKModule σ δ)
    (U : Submodule ℂ V) [FiniteDimensional ℂ U] (hU : ∀ k, ∀ e ∈ U, σ k e ∈ U) :
    ModuleRep R.compactPair := by
  have hd : R.IsKTypeDifferential σ δ := ⟨h.2.1, h.2.2.1⟩
  refine { Space := U
           groupAction := restrictRepresentation σ U hU
           lieAction := restrictLieHom δ U fun X _ he => hd.apply_mem hU X he
           isGKModule := ?_ }
  exact ⟨fun x => by unfold FiniteVectors.IsFiniteVector; infer_instance,
    (hd.restrict U hU).1, (hd.restrict U hU).2, fun k X x => Subtype.ext (h.2.2.2 k X x.val)⟩

private theorem finite_tests_change_universe
    (hfin : ∀ (E : ModuleRep.{v,u,u} R.compactPair) [FiniteDimensional ℂ E.Space],
      FiniteDimensional ℂ (E.groupAction.IntertwiningMap σ))
    (E : ModuleRep.{v,u,w'} R.compactPair) [FiniteDimensional ℂ E.Space] :
    FiniteDimensional ℂ (E.groupAction.IntertwiningMap σ) := by
  let W := ULift.{u} (Fin (Module.finrank ℂ E.Space) → ℂ)
  let e : E.Space ≃ₗ[ℂ] W := (Module.finBasis ℂ E.Space).equivFun.trans ULift.moduleEquiv.symm
  let E' : ModuleRep.{v,u,u} R.compactPair := {
    Space := W
    groupAction := Clifford.transportRep e E.groupAction
    lieAction := transportLie e E.lieAction
    isGKModule := R.compactPair.isGKModule_transport E.isGKModule e }
  let : FiniteDimensional ℂ E'.Space := e.finiteDimensional
  let := hfin E'
  let F : E.groupAction.IntertwiningMap σ →ₗ[ℂ] E'.groupAction.IntertwiningMap σ := {
    toFun T := {
      toLinearMap := T.toLinearMap.comp e.symm.toLinearMap
      isIntertwining' k := LinearMap.ext fun x => by
        change T (e.symm (e (E.groupAction k (e.symm x)))) = σ k (T (e.symm x))
        rw [e.symm_apply_apply, T.isIntertwining] }
    map_add' _ _ := Representation.IntertwiningMap.ext rfl
    map_smul' _ _ := Representation.IntertwiningMap.ext rfl }
  apply FiniteDimensional.of_injective F
  intro T S h
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_)
  have he : T (e.symm (e x)) = S (e.symm (e x)) := congrArg (fun t => t (e x)) h
  rw [e.symm_apply_apply] at he
  exact he

private theorem finite_common_kernel {ι D : Type*} [AddCommGroup D] [Module ℂ D]
    [FiniteDimensional ℂ D] (f : ι → D →ₗ[ℂ] V) :
    ∃ s : Finset ι, ∀ x, (∀ i : s, f i x = 0) → ∀ i, f i x = 0 := by
  classical
  let K (s : Finset ι) := ⨅ i : s, LinearMap.ker (f i)
  have mem (s : Finset ι) (x : D) : x ∈ K s ↔ ∀ i : s, f i x = 0 := by
    simp only [K, Submodule.mem_iInf, LinearMap.mem_ker]
  let P (n : ℕ) := ∃ s : Finset ι, Module.finrank ℂ (K s) = n
  have hex : ∃ n, P n := ⟨_, ∅, rfl⟩
  obtain ⟨s, hs⟩ := Nat.find_spec hex
  refine ⟨s, fun x hx i => ?_⟩
  have hle : K (insert i s) ≤ K s := fun y hy => (mem s y).mpr fun j =>
    (mem _ y).mp hy ⟨j, Finset.mem_insert_of_mem j.property⟩
  have he := Submodule.eq_of_le_of_finrank_le hle
    (hs.le.trans (Nat.find_min' hex ⟨insert i s, rfl⟩))
  have hx' : x ∈ K (insert i s) := he.symm ▸ (mem s x).mpr hx
  exact (mem _ x).mp hx' ⟨i, Finset.mem_insert_self _ _⟩

/-- Finite multiplicities against all finite-dimensional modules of the compact pair
imply admissibility against continuous matrix representations. -/
theorem admissible_of_compact_tests (h : R.compactPair.IsGKModule σ δ)
    (hfin : ∀ (E : ModuleRep.{v,u,u} R.compactPair) [FiniteDimensional ℂ E.Space],
      FiniteDimensional ℂ (E.groupAction.IntertwiningMap σ)) : IsAdmissibleGKModule σ := by
  intro d τ _
  let I := gkIntertwiners σ d τ
  obtain ⟨s, hs⟩ := finite_common_kernel (fun T : I => T.val)
  let F := LinearMap.pi fun i : s => i.val.val
  let U := LinearMap.range F
  let S := piRepresentation (V := fun _ : s => V) fun _ => σ
  let D := piLieAction (V := fun _ : s => V) fun _ => δ
  have hpi : R.compactPair.IsGKModule S D := IsGKModule.pi R.compactPair fun _ => h
  have hcov (k : R.maximalCompact) (x : Fin d → ℂ) : F (τ k *ᵥ x) = S k (F x) :=
    funext fun i => i.val.property k x
  have hU : ∀ k, ∀ e ∈ U, S k e ∈ U := by
    rintro k _ ⟨x, rfl⟩
    exact ⟨_, hcov k x⟩
  let : FiniteDimensional ℂ (compactSubmodule hpi U hU).Space :=
    inferInstanceAs (FiniteDimensional ℂ U)
  let : FiniteDimensional ℂ ((restrictRepresentation S U hU).IntertwiningMap σ) :=
    finite_tests_change_universe hfin (compactSubmodule hpi U hU)
  obtain ⟨r, hr⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  have hf (T : I) (x : Fin d → ℂ) : T.val (r (F.rangeRestrict x)) = T.val x := by
    rw [← sub_eq_zero, ← map_sub]
    apply hs _ _ T
    have he : F (r (F.rangeRestrict x)) = F x :=
      congrArg Subtype.val (LinearMap.congr_fun hr (F.rangeRestrict x))
    intro i
    exact (map_sub i.val.val _ _).trans (sub_eq_zero.mpr (congrFun he i))
  let L : I →ₗ[ℂ] (restrictRepresentation S U hU).IntertwiningMap σ := {
    toFun T := {
      toLinearMap := T.val.comp r
      isIntertwining' k := by
        apply LinearMap.ext
        rintro ⟨_, x, rfl⟩
        have e : restrictRepresentation S U hU k (F.rangeRestrict x) =
            F.rangeRestrict (τ k *ᵥ x) := Subtype.ext (hcov k x).symm
        change T.val (r (restrictRepresentation S U hU k (F.rangeRestrict x))) =
          σ k (T.val (r (F.rangeRestrict x)))
        rw [e, hf, hf, T.property] }
    map_add' _ _ := Representation.IntertwiningMap.ext rfl
    map_smul' _ _ := Representation.IntertwiningMap.ext rfl }
  apply FiniteDimensional.of_injective L
  intro T T' e
  refine Subtype.ext (LinearMap.ext fun x => ?_)
  rw [← hf T x, ← hf T' x]
  exact congrArg (fun t => t (F.rangeRestrict x)) e

end Langlands.RealReductive.Zuckerman
