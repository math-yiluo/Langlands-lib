import Langlands.Representation.Archimedean.CompactFiniteClosure
import Langlands.Representation.Archimedean.CompactManifoldTestAverage
import Langlands.Representation.Archimedean.HarishChandraIntegratedSmoothVectors
import Langlands.Representation.Archimedean.ManifoldSmoothVectorEnvelopingAction
import Langlands.Representation.Archimedean.SmoothAction

/-! # Smoothness and differentiation of compact-finite Hilbert vectors -/

noncomputable section

open Function Langlands.Analysis Langlands.Geometry.Manifold MeasureTheory Set
open scoped ContDiff Manifold TensorProduct Topology

set_option autoImplicit false

namespace Langlands.Archimedean.IrreducibleUnitaryHilbertRepresentation

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace H G] [LieGroup I ∞ G] [MeasurableSpace G] [BorelSpace G] {K : Subgroup G}
  (π : IrreducibleUnitaryHilbertRepresentation G K)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

section Smoothness

variable [CompactSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
  (μ : Measure G) [μ.IsHaarMeasure]

local notation "j" => (ContinuousMap.mk Subtype.val continuous_subtype_val : C(K, G))

include μ in
private theorem isSmoothVector_compactWeightedOrbit_of_finiteRange (a : C(K, ℂ))
    (hfin : FiniteDimensional ℂ
      (compactWeightedOrbit ν π.action π.continuous_action j a).toLinearMap.range)
    (v : π.Space) :
    IsSmoothVector I π.action (compactWeightedOrbit ν π.action π.continuous_action j a v) := by
  let T := compactWeightedOrbit ν π.action π.continuous_action j a
  let W := T.toLinearMap.range
  let : FiniteDimensional ℂ W := hfin
  let T' : π.Space →L[ℂ] W := T.codRestrict W (fun u ↦ ⟨u, rfl⟩)
  let S := (smoothVectors I π.action).comap W.subtype
  have hclosed : IsClosed (T' ⁻¹' (S : Set W)) :=
    S.closed_of_finiteDimensional.preimage T'.continuous
  have hsub : (range fun f : ManifoldTestFunction I G ↦ π.integratedAction I μ f v) ⊆
      T' ⁻¹' (S : Set W) := by
    rintro _ ⟨f, rfl⟩
    change IsSmoothVector I π.action (T (π.integratedAction I μ f v))
    change IsSmoothVector I π.action ((T.comp (π.integratedAction I μ f)) v)
    rw [← π.integratedAction_leftAverageManifoldTest I ν μ]
    exact π.isSmoothVector_integratedAction I μ _ v
  exact closure_minimal hsub hclosed (π.mem_closure_integratedAction_range I μ v)

include ν μ in
/-- In the admissible Hilbert representation, every vector with finite
compact orbit span is a smooth vector for the ambient group. -/
theorem isSmoothVector_of_compactFinite [ν.IsMulLeftInvariant] {v : π.Space}
    (hv : FiniteVectors.IsFiniteVector π.restrictToCompact v) : IsSmoothVector I π.action v := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let ρ := normCompactRepresentation K π.action
  let S := FiniteVectors.orbitSubrepresentation ρ v
  let : FiniteDimensional ℂ S.toSubmodule := hv
  let u : S.toSubmodule := ⟨v, FiniteVectors.self_mem_orbitSpan ρ v⟩
  let b := Module.finBasis ℂ S.toSubmodule
  let τ := Langlands.KFiniteDual.subMatrix S
  have hτ : Continuous τ := continuous_normCompact_subMatrix K π.action π.continuous_action S
  rw [← show (u : π.Space) = v from rfl,
    ← sum_compactReconstructionWeight K π.action π.continuous_action ν S u]
  apply (smoothVectors I π.action).sum_mem
  intro i _
  apply isSmoothVector_compactWeightedOrbit_of_finiteRange I π ν μ
  exact finiteDimensional_range_compactWeightedOrbit K ν π.action π.continuous_action τ
    (compactInverseCoordinateWeight τ hτ i)
    (compactInverseCoordinateWeight_translate τ hτ i) π.admissible hτ (b.equivFun u)

end Smoothness

section Differentiation

/-- The compact-finite submodule inside the space of smooth vectors. -/
def compactFiniteSmoothPart : Submodule ℂ (smoothVectors I π.action) :=
  π.finitePart.toSubmodule.comap (smoothVectors I π.action).subtype

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔘" => UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] 𝔤)

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- Differentiation in any Lie algebra direction preserves compact finiteness
on the smooth vectors. -/
theorem smoothLieDerivative_mem_compactFiniteSmoothPart (X : 𝔤)
    {v : smoothVectors I π.action} (hv : v ∈ π.compactFiniteSmoothPart I) :
    smoothLieDerivative I π.action X v ∈ π.compactFiniteSmoothPart I := by
  let ρ : Representation ℂ K (smoothVectors I π.action) :=
    (smoothRepresentation I π.action).comp K.subtype
  let T : ρ.IntertwiningMap π.restrictToCompact :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (smoothVectors I π.action).subtype
      (fun _ _ ↦ rfl)
  have hT : Injective T := Subtype.val_injective
  have hvρ : FiniteVectors.IsFiniteVector ρ v := (FiniteVectors.isFiniteVector_map_iff T hT v).mp hv
  let W := FiniteVectors.orbitSpan ρ v
  let : FiniteDimensional ℂ W := hvρ
  let b := Module.finBasis ℝ 𝔤
  let L := (SmoothVectorManifold.lieAction I π.action).toLinearMap
  let U := ⨆ i, W.map (L (b i))
  let : FiniteDimensional ℂ U := Submodule.finiteDimensional_iSup _
  apply (FiniteVectors.isFiniteVector_map_iff T hT _).mpr
  apply Submodule.finiteDimensional_of_le (S₂ := U)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  let Y := groupTangentConjugation I (k : G) X
  have hcov : ρ k (smoothLieDerivative I π.action X v) = L Y (ρ k v) := by
    apply Subtype.ext
    change π.action (k : G) (lieDerivative I π.action X v) =
      lieDerivative I π.action Y (π.action (k : G) v)
    have he : SmoothAction.conjugateDirection I (k : G) =
        groupTangentConjugation I (k : G)⁻¹ := by
      unfold SmoothAction.conjugateDirection groupTangentConjugation
      rw [inv_inv]
    rw [SmoothAction.lieDerivative_apply I π.action (k : G) Y v.property, he]
    exact (congrArg (fun Z : 𝔤 ↦ π.action (k : G) (lieDerivative I π.action Z v))
      (groupTangentConjugation_inv_apply I (k : G) X)).symm
  change ρ k (smoothLieDerivative I π.action X v) ∈ U
  rw [hcov, ← b.sum_repr Y, map_sum, LinearMap.sum_apply]
  refine U.sum_mem fun i _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply]
  have hi : W.map (L (b i)) ≤ U := le_iSup (fun i ↦ W.map (L (b i))) i
  exact hi ((W.map (L (b i))).smul_mem (b.repr Y i : ℂ)
    (Submodule.mem_map_of_mem (FiniteVectors.action_mem_orbitSpan ρ k v)))

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The enveloping algebra also preserves the compact-finite submodule. -/
theorem envelopingAction_mem_compactFiniteSmoothPart (z : 𝔘)
    {v : smoothVectors I π.action} (hv : v ∈ π.compactFiniteSmoothPart I) :
    SmoothVectorManifold.envelopingAction I π.action z v ∈ π.compactFiniteSmoothPart I := by
  let P := π.compactFiniteSmoothPart I
  let A := SmoothVectorManifold.envelopingAction I π.action
  change A z v ∈ P
  induction z using InfinitesimalCharacter.envInduction generalizing v with
  | algebraMap c =>
    rw [A.commutes]
    exact P.smul_mem c hv
  | «ι» Z =>
    refine TensorProduct.inductionOn
      (motive := fun W : ℂ ⊗[ℝ] 𝔤 ↦ A (UniversalEnvelopingAlgebra.ι ℂ W) v ∈ P) Z ?_ ?_
    · intro c X
      have he : A (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) v =
          c • smoothLieDerivative I π.action X v :=
        Subtype.ext (SmoothVectorManifold.envelopingAction_ι_tmul I π.action c X v)
      rw [he]
      exact P.smul_mem c (π.smoothLieDerivative_mem_compactFiniteSmoothPart I X hv)
    · intro Z W hZ hW
      simp only [map_add, LinearMap.add_apply]
      exact P.add_mem hZ hW
  | add z w hz hw =>
    simp only [map_add, LinearMap.add_apply]
    exact P.add_mem (hz hv) (hw hv)
  | mul z w hz hw =>
    rw [map_mul, Module.End.mul_apply]
    exact hz (hw hv)

/-- The complex enveloping algebra action restricted to the compact-finite
submodule of the smooth vectors. -/
def compactFiniteEnvelopingAction : 𝔘 →ₐ[ℂ] Module.End ℂ (π.compactFiniteSmoothPart I) where
  toFun z := (SmoothVectorManifold.envelopingAction I π.action z).restrict
    (fun _ hv ↦ π.envelopingAction_mem_compactFiniteSmoothPart I z hv)
  map_one' := LinearMap.ext fun v ↦ Subtype.ext (congrArg (fun T ↦ T v.val)
    (map_one (SmoothVectorManifold.envelopingAction I π.action)))
  map_mul' z w := LinearMap.ext fun v ↦ Subtype.ext (congrArg (fun T ↦ T v.val)
    (map_mul (SmoothVectorManifold.envelopingAction I π.action) z w))
  map_zero' := LinearMap.ext fun v ↦ Subtype.ext (congrArg (fun T ↦ T v.val)
    (map_zero (SmoothVectorManifold.envelopingAction I π.action)))
  map_add' z w := LinearMap.ext fun v ↦ Subtype.ext (congrArg (fun T ↦ T v.val)
    (map_add (SmoothVectorManifold.envelopingAction I π.action) z w))
  commutes' c := LinearMap.ext fun v ↦ Subtype.ext (congrArg (fun T ↦ T v.val)
    ((SmoothVectorManifold.envelopingAction I π.action).commutes c))

end Differentiation

end Langlands.Archimedean.IrreducibleUnitaryHilbertRepresentation
