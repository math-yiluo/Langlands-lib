import Langlands.Representation.RealReductive.ParabolicNilradicalContraction

/-! # Global exponential coordinates on the parabolic nilradical -/

noncomputable section

set_option autoImplicit false

open Filter
open scoped ContDiff Topology

namespace Langlands.RealReductive.ParabolicPair

open Langlands.LinearLieGroup Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private theorem lieSubmodule_contractUnits :
    lieSubmodule P.contractUnits P.isClosed_contractUnits = P.nilradical := by
  rw [P.nilradical_eq_lieAlgebra_inf_contractionSpace, R.lieAlgebra_toSubmodule]
  exact lieSubmodule_contractionSubgroup R.isClosed_range P.regularUnit

private theorem bijOn_expUnit_nilradical :
    Set.BijOn (expUnit 𝔸) (P.nilradical : Set 𝔸) (P.contractUnits : Set 𝔸ˣ) := by
  rw [← P.lieSubmodule_contractUnits]
  exact bijOn_expUnit_contractionSubgroup R.isClosed_range P.regularUnit_mem_range

private def nilradicalLieInclusion : P.nilradical →ₗ[ℝ] R.lieAlgebra :=
  Submodule.inclusion (by rw [P.nilradical_eq_lieAlgebra_inf_contractionSpace]; exact inf_le_left)

private def nilradicalExp (X : P.nilradical) : P.nilradicalSubgroup :=
  ⟨R.exp (P.nilradicalLieInclusion X), P.exp_mem_nilradicalSubgroup X.property⟩

private theorem toUnits_nilradicalExp (X : P.nilradical) :
    R.toUnits (P.nilradicalExp X : G) = expUnit 𝔸 (X : 𝔸) :=
  R.toUnits_exp _

private def nilradicalExpEquiv : P.nilradical ≃ P.nilradicalSubgroup :=
  Equiv.ofBijective P.nilradicalExp <| by
    constructor
    · intro X Y h
      apply Subtype.ext
      apply P.bijOn_expUnit_nilradical.injOn X.property Y.property
      rw [← P.toUnits_nilradicalExp X, ← P.toUnits_nilradicalExp Y, h]
    · intro n
      obtain ⟨X, hX, he⟩ := P.bijOn_expUnit_nilradical.surjOn
        (P.toUnits_mem_contractUnits_iff.mpr n.property)
      refine ⟨⟨X, hX⟩, Subtype.ext (R.toUnits_injective ?_)⟩
      exact (P.toUnits_nilradicalExp ⟨X, hX⟩).trans he

private theorem exists_nilradicalLog_extension (n : P.nilradicalSubgroup) :
    ∃ (U : Set 𝔸) (f : 𝔸 → P.nilradical), IsOpen U ∧ (R.toUnits (n : G) : 𝔸) ∈ U ∧
      ContDiffOn ℝ ∞ f U ∧ ∀ m : P.nilradicalSubgroup, (R.toUnits (m : G) : 𝔸) ∈ U →
        P.nilradicalExpEquiv.symm m = f (R.toUnits (m : G) : 𝔸) := by
  obtain ⟨U, f, hU, hn, hf, he⟩ := exists_contractionLog_extension
    R.isClosed_range P.regularUnit_mem_range (P.toUnits_mem_contractUnits_iff.mpr n.property)
  let p := subspaceProj P.nilradical
  refine ⟨U, p ∘ f, hU, hn, p.contDiff.comp_contDiffOn hf, ?_⟩
  intro m hm
  obtain ⟨hx, hExp⟩ := he (R.toUnits (m : G)) (P.toUnits_mem_contractUnits_iff.mpr m.property) hm
  change f (R.toUnits (m : G) : 𝔸) ∈ lieSubmodule P.contractUnits P.isClosed_contractUnits at hx
  rw [P.lieSubmodule_contractUnits] at hx
  have hp : (p (f (R.toUnits (m : G) : 𝔸)) : 𝔸) = f (R.toUnits (m : G) : 𝔸) :=
    congrArg Subtype.val (subspaceProj_coe P.nilradical ⟨_, hx⟩)
  apply P.nilradicalExpEquiv.symm_apply_eq.mpr
  apply Subtype.ext
  apply R.toUnits_injective
  change R.toUnits (m : G) = R.toUnits (P.nilradicalExp (p (f (R.toUnits (m : G) : 𝔸))) : G)
  rw [P.toUnits_nilradicalExp, hp, hExp]

/-- Exponentiation gives global coordinates on the nilradical subgroup. -/
def nilradicalExpHomeomorph : P.nilradical ≃ₜ P.nilradicalSubgroup where
  toEquiv := P.nilradicalExpEquiv
  continuous_toFun := by
    change Continuous P.nilradicalExp
    exact (R.continuous_exp.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  continuous_invFun := by
    apply continuous_iff_continuousAt.mpr
    intro n
    obtain ⟨U, f, hU, hn, hf, he⟩ := P.exists_nilradicalLog_extension n
    have hv : Continuous (fun m : P.nilradicalSubgroup => (R.toUnits (m : G) : 𝔸)) :=
      Units.continuous_val.comp (R.isEmbedding.continuous.comp continuous_subtype_val)
    have hUn : U ∈ 𝓝 (R.toUnits (n : G) : 𝔸) := hU.mem_nhds hn
    have hvn := hv.continuousAt (x := n)
    refine ((hf.continuousOn.continuousAt hUn).comp_of_eq hvn rfl).congr_of_eventuallyEq ?_
    filter_upwards [hvn.eventually hUn] with m hm
    exact he m hm

@[simp] theorem toUnits_nilradicalExpHomeomorph (X : P.nilradical) :
    R.toUnits (P.nilradicalExpHomeomorph X : G) = expUnit 𝔸 (X : 𝔸) :=
  P.toUnits_nilradicalExp X

@[simp] theorem nilradicalExpHomeomorph_zero : P.nilradicalExpHomeomorph 0 = 1 := by
  apply Subtype.ext
  change R.exp (P.nilradicalLieInclusion 0) = 1
  rw [map_zero, R.exp_zero]

@[simp] theorem nilradicalExpHomeomorph_neg (X : P.nilradical) :
    P.nilradicalExpHomeomorph (-X) = (P.nilradicalExpHomeomorph X)⁻¹ := by
  apply Subtype.ext
  change R.exp (P.nilradicalLieInclusion (-X)) = (R.exp (P.nilradicalLieInclusion X))⁻¹
  rw [map_neg, R.exp_neg]

/-- In the ambient algebra the exponential coordinate map is smooth. -/
theorem contDiff_toUnits_nilradicalExpHomeomorph :
    ContDiff ℝ ∞ (fun X : P.nilradical => (R.toUnits (P.nilradicalExpHomeomorph X : G) : 𝔸)) := by
  simp only [P.toUnits_nilradicalExpHomeomorph, coe_expUnit]
  exact (contDiff_exp 𝔸).comp P.nilradical.subtypeL.contDiff

/-- A smooth map into the ambient algebra taking values in the nilradical subgroup has
smooth logarithmic coordinates. -/
theorem contDiff_nilradicalLog_comp {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → P.nilradicalSubgroup} (hg : ContDiff ℝ ∞ (fun x => (R.toUnits (g x : G) : 𝔸))) :
    ContDiff ℝ ∞ (fun x => P.nilradicalExpHomeomorph.symm (g x)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨U, f, hU, hx, hf, he⟩ := P.exists_nilradicalLog_extension (g x)
  refine ((hf.contDiffAt (hU.mem_nhds hx)).comp x hg.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hg.continuous.continuousAt.eventually (hU.mem_nhds hx)] with y hy
  exact he (g y) hy

end Langlands.RealReductive.ParabolicPair
