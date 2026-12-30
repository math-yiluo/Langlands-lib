import Langlands.GroupScheme.Torus.WeightDecomposition
import Langlands.GroupScheme.Lie.AffineBracketAdjoint
import Langlands.GroupScheme.Lie.TorusRegularElement
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates
import Langlands.Endoscopy.Weighted.ToralDeterminant

/-! # Joint eigenvectors of torus tangents are sums of weight vectors -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.LieKernel.NonstandardChangeWeights

open Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false

universe u

section Linear

variable {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M] {X : Type*}
  [DecidableEq X]

open Classical in
/-- In an internal direct sum of common eigenspaces, a nonzero common eigenvector has a
summand whose eigenvalues are the given ones. -/
theorem exists_index_of_eigen {W : X → Submodule k M} (hW : DirectSum.IsInternal W)
    {J : Type*} (a : J → M →ₗ[k] M) (d : J → X → k)
    (ha : ∀ j χ, ∀ w ∈ W χ, a j w = d j χ • w) (m : J → k) {u : M} (hu : u ≠ 0)
    (h : ∀ j, a j u = m j • u) :
    ∃ χ, W χ ≠ ⊥ ∧ ∀ j, d j χ = m j := by
  obtain ⟨f, hf⟩ := hW.2 u
  have hu' : u = ∑ ψ ∈ f.support, ((f ψ : W ψ) : M) := by
    rw [← hf, DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
    rfl
  obtain ⟨χ, hχ⟩ : ∃ χ, f χ ≠ 0 := by
    by_contra hne
    push Not at hne
    apply hu
    rw [hu']
    exact Finset.sum_eq_zero fun ψ _ => by rw [hne ψ]; rfl
  refine ⟨χ, ?_, fun j => ?_⟩
  · intro hbot
    apply hχ
    have hm : ((f χ : W χ) : M) ∈ (⊥ : Submodule k M) := hbot ▸ (f χ).property
    exact Subtype.ext ((Submodule.mem_bot k).mp hm)
  · let c : X → k := fun ψ => d j ψ - m j
    let g : DirectSum X (fun ψ => W ψ) :=
      DFinsupp.mapRange (fun ψ x => c ψ • x) (fun ψ => smul_zero _) f
    have hg : DirectSum.coeAddMonoidHom W g = DirectSum.coeAddMonoidHom W 0 := by
      rw [map_zero, DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum_mapRange_index
        (fun ψ => by simp)]
      have hb := h j
      rw [hu', map_sum, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at hb
      rw [DFinsupp.sum, ← hb]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [Submodule.coe_smul, ha j ψ _ (f ψ).property, sub_smul]
    have hg0 : g = 0 := hW.1 hg
    have hgχ : c χ • f χ = 0 := by
      have := congrArg (fun g : DirectSum X (fun ψ => W ψ) => g χ) hg0
      simpa [g] using this
    rcases smul_eq_zero.mp hgχ with hc | hc
    · exact sub_eq_zero.mp hc
    · exact absurd hc hχ

end Linear

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ G)

/-- A torus tangent acts on a weight vector by the differential of its weight. -/
theorem bracket_of_mem_weightSpace (ξ : lieKernel T.toGrp k) {χ : characterLattice T}
    {w : Additive (lieKernel G k)} (hw : w ∈ weightSpace i χ) :
    ⁅Additive.ofMul (Lie.targetMap i k ξ), w⁆ =
      (Lie.characterValue χ ξ.val : DualNumber k).snd • w := by
  let C := Lie.finiteCoordinates G
  apply (C.equiv (.of k k)).injective
  rw [← Lie.adjointDifferentialLieHom_apply_bracket C, map_smul]
  exact Lie.adjointDifferentialFamily_targetMap_of_mem_weightSpace C i hw ξ

open Classical in
/-- A nonzero joint eigenvector of a family of torus tangents has a weight whose
differential gives all the eigenvalues. -/
theorem exists_weight_of_eigen (hT : IsSplitTorus T.toGrp) {J : Type*}
    (ξ : J → lieKernel T.toGrp k) (m : J → k) {u : Additive (lieKernel G k)} (hu : u ≠ 0)
    (h : ∀ j, ⁅Additive.ofMul (Lie.targetMap i k (ξ j)), u⁆ = m j • u) :
    ∃ χ : characterLattice T, weightSpace i χ ≠ ⊥ ∧
      ∀ j, (Lie.characterValue χ (ξ j).val : DualNumber k).snd = m j :=
  exists_index_of_eigen (isInternal_weightSpace_of_isSplitTorus k G T hT i)
    (fun j => LieAlgebra.ad k _ (Additive.ofMul (Lie.targetMap i k (ξ j))))
    (fun j χ => (Lie.characterValue χ (ξ j).val : DualNumber k).snd)
    (fun j _ _ hw => bracket_of_mem_weightSpace i (ξ j) hw) m hu h

end Langlands.Endoscopy.LieKernel.NonstandardChangeWeights
