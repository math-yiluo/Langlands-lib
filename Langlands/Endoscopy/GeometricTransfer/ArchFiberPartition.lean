import Langlands.Endoscopy.GeometricTransfer.ArchGermPartition
import Langlands.Endoscopy.GeometricTransfer.KJet

/-! # Orbital localization over finite sets of parameters -/

noncomputable section
open Filter Set Topology
open scoped Function
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchOrbital
universe u v w a b t
variable {A : ArchOrbital.{u,v,w}}

/-- Separate a finite set of parameter values, including the empty set. -/
def TestStages.fiberPartition (R : TestStages.{u,v,w,a} A) (hf : R.FinalTo A.Q)
    {P : Type b} [TopologicalSpace P] [T2Space P] (r : A.tests.Index → P)
    (s : Set P) [Finite s] {S : Set A.X} {U : s → Set A.X}
    (joint : A.Cutoffs S (comap r (𝓝ˢ s)))
    (piece : ∀ i : s, A.Cutoffs (U i) (comap r (𝓝 (i : P)))) : A.GermPartition S U := by
  let L := fun i : s => comap r (𝓝 (i : P))
  have h : 𝓝ˢ s = ⨆ i : s, 𝓝 (i : P) := by
    ext V
    rw [mem_nhdsSet_iff_forall, Filter.mem_iSup]
    exact ⟨fun h i => h i i.prop, fun h i hi => h ⟨i, hi⟩⟩
  rw [h, comap_iSup] at joint
  have hd : Pairwise (Disjoint on L) := fun i k hik =>
    disjoint_comap (disjoint_nhds_nhds.mpr (fun he => hik (Subtype.ext he)))
  apply R.partition hf L joint piece
  obtain ⟨V, hv, hs⟩ := hd.exists_mem_filter_of_disjoint
  intro i
  refine ⟨V i, hv i, fun k hk => mem_of_superset (hv k) ?_⟩
  exact Set.disjoint_left.mp (hs hk)

namespace GermPartition
variable {ι : Type b} [Fintype ι] {S : Set A.X} {U : ι → Set A.X}
  (P : A.GermPartition S U)

/-- Combine closed systems of coefficients using the actual local restrictions. -/
def coefficients (J : ∀ i, Coefficients.{u,v,w,t} A (U i)) :
    Coefficients.{u,v,w,max b t} A S where
  Index := Σ i, (J i).Index
  read := (JetModel.product fun i => (J i).model).coeff.comp P.equiv.toContinuousLinearMap
  closed := (JetModel.product fun i => (J i).model).closed.comp P.equiv.toHomeomorph.isClosedEmbedding

@[simp] theorem coefficients_read (J : ∀ i, Coefficients.{u,v,w,t} A (U i)) (x : A.Q)
    (i : ι) (j : (J i).Index) :
    (P.coefficients J).read (A.localize S x) ⟨i, j⟩ = (J i).read (A.localize (U i) x) j := rfl

/-- A distribution on the joint support gives a distribution on each piece. -/
def component (i : ι) (d : A.supported S) : A.supported (U i) :=
  A.supportedEquiv _ (((A.supportedEquiv S).symm d).comp (P.insert i))

omit [Fintype ι] in
@[simp] theorem component_apply (i : ι) (d : A.supported S) (x : A.Q) :
    (P.component i d).val x = d.val (P.select i x) := by
  exact congrArg (fun e : A.supported S => e.val (P.select i x))
    ((A.supportedEquiv S).apply_symm_apply d)

/-- A tuple of distributions acts by summing on the joint support. -/
def total (d : ∀ i, A.supported (U i)) : A.supported S :=
  A.supportedEquiv S (∑ i, ((A.supportedEquiv (U i)).symm (d i)).comp (P.restrict i))

@[simp] theorem total_apply (d : ∀ i, A.supported (U i)) (x : A.Q) :
    (P.total d).val x = ∑ i, (d i).val x := by
  rw [total, supportedEquiv_apply, sum_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun e : A.supported (U i) => e.val x)
    ((A.supportedEquiv (U i)).apply_symm_apply (d i))

/-- Distributional direct sum for the finite partition. -/
def sumEquiv : (∀ i, A.supported (U i)) ≃ₗ[ℂ] A.supported S where
  toFun := P.total
  invFun d i := P.component i d
  left_inv d := by
    funext i
    apply (A.supportedEquiv (U i)).symm.injective
    simp only [component, total, LinearEquiv.symm_apply_apply]
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.comp_apply, sum_apply, Fintype.sum_eq_single i]
    · rw [ContinuousLinearMap.comp_apply, P.restrict_insert]
    · intro k hk
      rw [ContinuousLinearMap.comp_apply, P.restrict_insert_of_ne hk, map_zero]
  right_inv d := by
    apply (A.supportedEquiv S).symm.injective
    simp only [component, total, LinearEquiv.symm_apply_apply]
    apply ContinuousLinearMap.ext
    intro x
    rw [sum_apply]
    simp only [ContinuousLinearMap.comp_apply, ← map_sum, P.sum_insert]
  map_add' d e := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    simp only [total_apply, Submodule.coe_add, add_apply, Pi.add_apply,
      Finset.sum_add_distrib]
  map_smul' c d := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    simp only [total_apply, RingHom.id_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
      smul_apply, Finset.smul_sum]

@[simp] theorem sumEquiv_apply (d : ∀ i, A.supported (U i)) (x : A.Q) :
    (P.sumEquiv d).val x = ∑ i, (d i).val x := P.total_apply d x

end GermPartition
end Langlands.Endoscopy.GeometricTransfer.ArchOrbital
