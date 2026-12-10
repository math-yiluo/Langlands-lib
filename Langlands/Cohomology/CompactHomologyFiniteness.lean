import Langlands.Analysis.FrechetCompactQuotient
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Metrizable.Uniformity

/-! # Finiteness of homology from a compact map on the middle term -/

open CategoryTheory Set Filter
open scoped Uniformity

namespace Langlands.Cohomology

universe u

/-- Suppose a chain map of short complexes of complex vector spaces is compact on the middle
term and surjective on homology. If the cycle spaces and the source of the target boundary map
have the indicated Fréchet structures, the target homology is finite-dimensional. -/
theorem finite_homology_of_compact_middle {S T : ShortComplex (ModuleCat.{u} ℂ)}
    [UniformSpace S.X₂] [IsUniformAddGroup S.X₂] [T2Space S.X₂]
    [FirstCountableTopology S.X₂] [CompleteSpace S.X₂]
    [Module ℝ S.X₂] [IsScalarTower ℝ ℂ S.X₂] [ContinuousSMul ℝ S.X₂]
    [LocallyConvexSpace ℝ S.X₂] [ContinuousConstSMul ℂ S.X₂]
    [UniformSpace T.X₁] [IsUniformAddGroup T.X₁] [T2Space T.X₁]
    [FirstCountableTopology T.X₁] [CompleteSpace T.X₁]
    [Module ℝ T.X₁] [IsScalarTower ℝ ℂ T.X₁] [ContinuousSMul ℝ T.X₁]
    [LocallyConvexSpace ℝ T.X₁]
    [UniformSpace T.X₂] [IsUniformAddGroup T.X₂] [T2Space T.X₂]
    [FirstCountableTopology T.X₂] [CompleteSpace T.X₂]
    [Module ℝ T.X₂] [IsScalarTower ℝ ℂ T.X₂] [ContinuousSMul ℝ T.X₂]
    [ContinuousSMul ℂ T.X₂]
    [TopologicalSpace S.X₃] [T1Space S.X₃] [TopologicalSpace T.X₃] [T1Space T.X₃]
    (φ : S ⟶ T) [Epi (ShortComplex.homologyMap φ)] (hSg : Continuous S.g)
    (hTf : Continuous T.f) (hTg : Continuous T.g) (hφ : IsCompactOperator φ.τ₂) :
    Module.Finite ℂ (T.homology : Type u) := by
  let E := S.g.hom.ker
  let Z := T.g.hom.ker
  have hE : IsClosed (E : Set S.X₂) := isClosed_singleton.preimage hSg
  have hZ : IsClosed (Z : Set T.X₂) := isClosed_singleton.preimage hTg
  let : IsUniformAddGroup E := IsUniformAddGroup.comap E.subtype
  let : IsUniformAddGroup Z := IsUniformAddGroup.comap Z.subtype
  let : CompleteSpace E := @IsClosed.completeSpace_coe _ _ _ _ hE
  let : CompleteSpace Z := @IsClosed.completeSpace_coe _ _ _ _ hZ
  let : FirstCountableTopology E := TopologicalSpace.Subtype.firstCountableTopology (E : Set S.X₂)
  let : FirstCountableTopology Z := TopologicalSpace.Subtype.firstCountableTopology (Z : Set T.X₂)
  let : ContinuousSMul ℝ E := continuousSMul_induced (E.subtype.restrictScalars ℝ)
  let : ContinuousSMul ℝ Z := continuousSMul_induced (Z.subtype.restrictScalars ℝ)
  let : LocallyConvexSpace ℝ E :=
    Topology.IsInducing.locallyConvexSpace (f := E.subtype.restrictScalars ℝ) .subtypeVal
  let : (𝓤 Z).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  let : PseudoMetricSpace Z := UniformSpace.pseudoMetricSpace Z
  let : BaireSpace Z := inferInstance
  have hφZ (x : E) : φ.τ₂ x.1 ∈ Z := by
    have h := ConcreteCategory.congr_hom φ.comm₂₃ x.1
    change T.g (φ.τ₂ x.1) = φ.τ₃ (S.g x.1) at h
    change T.g (φ.τ₂ x.1) = 0
    rw [h, show S.g x.1 = 0 from x.2, map_zero]
  let φ₂ : S.X₂ →L[ℂ] T.X₂ := ⟨φ.τ₂.hom, hφ.continuous⟩
  let r : E →L[ℂ] Z := (φ₂.domRestrict E).codRestrict Z hφZ
  let d : T.X₁ →L[ℂ] Z :=
    (⟨T.f.hom, hTf⟩ : T.X₁ →L[ℂ] T.X₂).codRestrict Z T.moduleCat_zero_apply
  have hr : IsCompactOperator r := (hφ.comp_clm E.subtypeL).codRestrict hφZ hZ
  let γ := ShortComplex.leftHomologyMapData φ S.moduleCatLeftHomologyData T.moduleCatLeftHomologyData
  have hφH : Epi γ.φH := by
    let : Epi (S.moduleCatLeftHomologyData.homologyIso.hom ≫ γ.φH) := by
      rw [← γ.homologyMap_comm]
      infer_instance
    exact epi_of_epi S.moduleCatLeftHomologyData.homologyIso.hom γ.φH
  have hφK : γ.φK = ModuleCat.ofHom r.toLinearMap := by
    apply (cancel_mono T.moduleCatLeftHomologyData.i).mp
    rw [γ.commi]
    rfl
  have hepi : Epi (γ.φK ≫ T.moduleCatLeftHomologyData.π) := by
    rw [← γ.commπ]
    infer_instance
  have hsurj := (ModuleCat.epi_iff_surjective _).1 hepi
  rw [hφK] at hsurj
  let : Module.Finite ℂ (T.moduleCatLeftHomologyData.H : Type u) := by
    change Module.Finite ℂ (Z ⧸ d.toLinearMap.range)
    exact Langlands.Analysis.finite_quotient_of_compact_map_surjective_mod_range r d hr hsurj
  exact Module.Finite.equiv T.moduleCatLeftHomologyData.homologyIso.toLinearEquiv.symm

end Langlands.Cohomology
