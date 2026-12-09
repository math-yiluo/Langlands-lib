import Langlands.Representation.Archimedean.HarishChandraCompactFiniteGeneration
import Langlands.Representation.Archimedean.ContinuousFiniteVectorsGKModule
import Langlands.Representation.Archimedean.HarishChandraRegularSet
import Langlands.Representation.Archimedean.RealGKSubmodule
import Langlands.Representation.CompactFiniteTensorRepresentation
import Langlands.Representation.SemisimpleFiltrationSplitting

/-! # The compact-finite module and its associated graded compact action -/

open Function Langlands.Algebra Langlands.Algebra.UniversalEnveloping
  Langlands.Geometry.Manifold MeasureTheory
open scoped ContDiff Manifold TensorProduct Topology

set_option autoImplicit false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  {K : Subgroup G}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔤ℂ" => ℂ ⊗[ℝ] 𝔤

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The complexified adjoint representation restricted to the compact subgroup. -/
noncomputable def complexCompactAdjoint (K : Subgroup G) : Representation ℂ K 𝔤ℂ where
  toFun g := complexGroupAdjoint I (g : G)
  map_one' := by
    change (groupTangentConjugation I (1 : G)).toLinearMap.baseChange ℂ = 1
    rw [groupTangentConjugation_one]
    exact LinearMap.baseChange_one (A := ℂ) ℝ E
  map_mul' g h := by
    change (groupTangentConjugation I ((g : G) * (h : G))).toLinearMap.baseChange ℂ =
      (groupTangentConjugation I (g : G)).toLinearMap.baseChange ℂ *
        (groupTangentConjugation I (h : G)).toLinearMap.baseChange ℂ
    rw [groupTangentConjugation_mul]
    exact LinearMap.baseChange_comp _ _

omit [I.Boundaryless] in
theorem continuous_complexCompactAdjoint_coefficient (v : 𝔤ℂ) (l : 𝔤ℂ →ₗ[ℂ] ℂ) :
    Continuous fun g : K ↦ l (complexCompactAdjoint I K g v) := by
  induction v using TensorProduct.inductionOn with
  | add v w hv hw =>
    simp only [map_add]
    exact hv.add hw
  | tmul a X =>
    let L : E →ₗ[ℝ] ℂ := (l.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ 𝔤 a)
    have h : Continuous (fun g : G ↦ (groupTangentConjugation I g : E →L[ℝ] E)) :=
      continuous_tangentConjugation I
    have hX : Continuous (fun k : K ↦ (groupTangentConjugation I (k : G) : E →L[ℝ] E) X) :=
      Continuous.clm_apply (E := E) (F := E) (h.comp continuous_subtype_val)
        (continuous_const : Continuous fun _ : K ↦ (X : E))
    have hL := L.continuous_of_finiteDimensional.comp hX
    change Continuous (fun k : K ↦ l (a ⊗ₜ[ℝ] groupTangentConjugation I (k : G) X)) at hL
    change Continuous (fun k : K ↦
      l ((groupTangentConjugation I (k : G)).toLinearMap.baseChange ℂ (a ⊗ₜ[ℝ] X)))
    simp only [LinearMap.baseChange_tmul]
    exact hL

namespace IrreducibleUnitaryHilbertRepresentation

variable [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CompactSpace K]
  (π : IrreducibleUnitaryHilbertRepresentation G K)

local notation "𝔘" => UniversalEnvelopingAlgebra ℂ 𝔤ℂ
local notation "P" => π.compactFiniteSmoothPart I
local notation "αV" => π.compactFiniteEnvelopingAction I
local notation "σ" => π.compactFiniteSmoothAction I

variable (ν : Measure K) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  (μ : Measure G) [μ.IsHaarMeasure]

/-- The compact-finite smooth module and the compact-finite Hilbert subspace
carry the same compact representation. -/
noncomputable def compactFiniteSmoothEquiv : (σ).Equiv π.compactAction :=
  let e : P ≃ₗ[ℂ] π.finitePart.toSubmodule :=
    { toFun := fun v ↦ ⟨v.val.val, v.property⟩
      invFun := fun w ↦ ⟨⟨w.val, π.isSmoothVector_of_compactFinite I ν μ w.property⟩, w.property⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  Representation.Equiv.mk e fun _ ↦ LinearMap.ext fun _ ↦ Subtype.ext rfl

include ν μ in
theorem hasContinuousFiniteOrbits_compactFiniteSmoothAction :
    Langlands.Representation.HasContinuousFiniteOrbits σ := by
  let β := π.action.comp K.subtype
  have h (x : π.Space) : Continuous fun k : K ↦ β k x :=
    π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
  have hf : Langlands.Representation.HasContinuousFiniteOrbits π.compactAction := by
    refine ⟨isFiniteVector_continuousFinite (α := β), fun v l ↦ ?_⟩
    exact (finiteOrbitFunctional (α := β) v l).continuous.comp
      (continuous_finiteOrbitCurve (α := β) h v)
  exact hf.of_equiv (π.compactFiniteSmoothEquiv I ν μ).symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace ↥K] in
theorem isAdmissibleGKModule_compactFiniteSmoothAction : IsAdmissibleGKModule σ := by
  let L : P →ₗ[ℂ] π.Space := (smoothVectors I π.action).subtype.comp (P).subtype
  let T : (σ).IntertwiningMap π.restrictToCompact :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ L fun _ _ ↦ rfl
  exact IsAdmissibleGKModule.of_injective (show IsAdmissibleGKModule π.restrictToCompact from π.admissible)
    T (Subtype.val_injective.comp Subtype.val_injective)

omit [I.Boundaryless] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace ↥K] in
private theorem adjointEnveloping_on_generator (k : K) (x : 𝔤ℂ) :
    adjointEnveloping I (k : G) (UniversalEnvelopingAlgebra.ι ℂ x) =
      UniversalEnvelopingAlgebra.ι ℂ (complexCompactAdjoint I K k x) := by
  simp only [adjointEnveloping, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- The action of the compact subgroup on the graded compact-finite module. -/
noncomputable def compactFiniteGradedAction (W : Subrepresentation (π.compactFiniteSmoothAction I)) :
    Representation ℂ K (FilteredModule.Graded (moduleFiltration 𝔤ℂ αV W.toSubmodule)) :=
  moduleGradedRepresentation (K := K) (L := 𝔤ℂ) αV σ W (fun k ↦ adjointEnveloping I (k : G))
    (complexCompactAdjoint I K) (adjointEnveloping_on_generator I)
    (π.compactFiniteSmoothAction_enveloping I)

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 80000 in
omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CompactSpace ↥K] in
theorem compactFiniteGradedAction_symmetric (W : Subrepresentation (π.compactFiniteSmoothAction I))
    (k : K) (s : SymmetricAlgebra ℂ 𝔤ℂ)
    (v : FilteredModule.Graded (moduleFiltration 𝔤ℂ αV W.toSubmodule)) :
    π.compactFiniteGradedAction I W k (moduleSymmetricAction (L := 𝔤ℂ) αV W.toSubmodule s v) =
      moduleSymmetricAction (L := 𝔤ℂ) αV W.toSubmodule
        (SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ 𝔤ℂ).comp (complexCompactAdjoint I K k)) s)
        (π.compactFiniteGradedAction I W k v) :=
  moduleGradedRepresentation_symmetric (K := K) (L := 𝔤ℂ) αV σ W
    (fun k ↦ adjointEnveloping I (k : G)) (complexCompactAdjoint I K)
    (adjointEnveloping_on_generator I) (π.compactFiniteSmoothAction_enveloping I) k s v

/-- When the chosen compact subspace generates the enveloping module,
the original compact action and its graded action are equivalent. -/
noncomputable def compactFiniteGradedEquiv (W : Subrepresentation (π.compactFiniteSmoothAction I))
    (hgen : letI : Module 𝔘 P := π.compactFiniteEnvelopingModule I
      Submodule.span 𝔘 (W.toSubmodule : Set P) = ⊤) :
    (π.compactFiniteSmoothAction I).Equiv (π.compactFiniteGradedAction I W) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : (σ).IsSemisimpleRepresentation :=
    (π.hasContinuousFiniteOrbits_compactFiniteSmoothAction I ν μ).isSemisimple
  exact FilteredModule.gradedEquiv (moduleFiltration 𝔤ℂ αV W.toSubmodule) σ _
    (moduleFiltration_mono (L := 𝔤ℂ) αV W.toSubmodule)
    fun v ↦ exists_mem_moduleFiltration (L := 𝔤ℂ) αV W.toSubmodule v hgen

end IrreducibleUnitaryHilbertRepresentation

end Langlands.Archimedean
