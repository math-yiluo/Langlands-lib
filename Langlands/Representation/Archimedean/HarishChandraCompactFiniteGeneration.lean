import Langlands.Representation.Archimedean.CompactFiniteInvariantClosure
import Langlands.Representation.Archimedean.FiniteIndexUnitaryGeneration
import Langlands.Representation.Archimedean.HarishChandraEnvelopingAdjoint

/-! # Finite generation of the compact-finite module -/

noncomputable section

open Function Langlands.Geometry.Manifold MeasureTheory Set
open scoped ContDiff Manifold Pointwise TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean.IrreducibleUnitaryHilbertRepresentation

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace H G] [LieGroup I ∞ G] [MeasurableSpace G] [BorelSpace G] {K : Subgroup G}
  [CompactSpace K] (π : IrreducibleUnitaryHilbertRepresentation G K)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔘" => UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] 𝔤)
local notation "P" => π.compactFiniteSmoothPart I

/-- The module structure given by the complex enveloping algebra action on
the compact-finite smooth vectors. -/
abbrev compactFiniteEnvelopingModule : Module 𝔘 P :=
  Module.compHom P (π.compactFiniteEnvelopingAction I).toRingHom

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CompactSpace ↥K] in
/-- The enveloping algebra module restricts to the usual complex scalar action. -/
theorem isScalarTower_compactFiniteEnvelopingModule :
    letI : Module 𝔘 P := π.compactFiniteEnvelopingModule I
    IsScalarTower ℂ 𝔘 P := by
  let : Module 𝔘 P := π.compactFiniteEnvelopingModule I
  exact ⟨fun c z w ↦ by
    change π.compactFiniteEnvelopingAction I (c • z) w =
      c • π.compactFiniteEnvelopingAction I z w
    rw [map_smul]
    rfl⟩

/-- The compact group action on the compact-finite smooth vectors. -/
def compactFiniteSmoothAction : Representation ℂ K P :=
  let S : Subrepresentation ((smoothRepresentation I π.action).comp K.subtype) :=
    { toSubmodule := P
      apply_mem_toSubmodule := fun k _ hv ↦ FiniteVectors.IsFiniteVector.action hv k }
  S.toRepresentation

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CompactSpace ↥K] in
/-- The compact group action intertwines the enveloping algebra action
with its adjoint conjugate. -/
theorem compactFiniteSmoothAction_enveloping (k : K) (z : 𝔘) (w : P) :
    π.compactFiniteSmoothAction I k (π.compactFiniteEnvelopingAction I z w) =
      π.compactFiniteEnvelopingAction I (adjointEnveloping I (k : G) z)
        (π.compactFiniteSmoothAction I k w) := by
  apply Subtype.ext
  apply Subtype.ext
  exact SmoothVectorManifold.apply_envelopingAction I π.action (k : G) (adjointEnveloping I (k : G))
    (adjointEnveloping_ι_tmul I (k : G)) z w.val

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem finite_quotient_connectedComponentOfOne [IsTopologicalGroup G]
    [Finite (ConnectedComponents G)] : Finite (G ⧸ Subgroup.connectedComponentOfOne G) := by
  apply Finite.of_injective
    (fun q : G ⧸ Subgroup.connectedComponentOfOne G ↦ ConnectedComponents.mk q.out)
  intro q q' h
  have hq : q'.out ∈ connectedComponent q.out := ConnectedComponents.coe_eq_coe'.mp h.symm
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
  apply QuotientGroup.eq.mpr
  change q.out⁻¹ * q'.out ∈ connectedComponent (1 : G)
  rw [← inv_mul_cancel q.out, ← smul_connectedComponent]
  exact smul_mem_smul_set hq

variable (ν : Measure K) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure G) [μ.IsHaarMeasure]

include ν μ in
/-- A finite-dimensional compact subrepresentation generates the
compact-finite module over the complex enveloping algebra. -/
theorem exists_finiteDimensional_compactSubmodule_spans [Finite (ConnectedComponents G)] :
    letI : Module 𝔘 P := π.compactFiniteEnvelopingModule I
    ∃ U : Subrepresentation (π.compactFiniteSmoothAction I),
      FiniteDimensional ℂ U.toSubmodule ∧ Submodule.span 𝔘 (U.toSubmodule : Set P) = ⊤ := by
  classical
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : Finite (G ⧸ Subgroup.connectedComponentOfOne G) := finite_quotient_connectedComponentOfOne
  let : Module 𝔘 P := π.compactFiniteEnvelopingModule I
  let : IsScalarTower ℂ 𝔘 P := π.isScalarTower_compactFiniteEnvelopingModule I
  let σ := π.compactFiniteSmoothAction I
  let L : P →ₗ[ℂ] π.Space := (smoothVectors I π.action).subtype.comp (P).subtype
  let T : σ.IntertwiningMap π.restrictToCompact :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ L fun _ _ ↦ rfl
  have hinj : Injective T := Subtype.val_injective.comp Subtype.val_injective
  have hd : Dense {v | FiniteVectors.IsFiniteVector π.restrictToCompact v} :=
    dense_finiteVectors_of_compactUnitary ν (π.action.comp K.subtype)
      (π.continuous_action.comp (continuous_subtype_val.prodMap continuous_id))
      (fun k ↦ π.unitary k)
  obtain ⟨t, ht, htgen⟩ := isFinitelyGeneratedAtFiniteIndex π.action π.unitary
    (Subgroup.connectedComponentOfOne G) π.irreducible hd
  let lift (i : t) : P :=
    ⟨⟨i.val, π.isSmoothVector_of_compactFinite I ν μ (ht i.property)⟩, ht i.property⟩
  let U := ⨆ i : t, FiniteVectors.orbitSpan σ (lift i)
  have hU (k : K) : U ≤ U.comap (σ k) := by
    refine iSup_le fun i x hx ↦ ?_
    exact le_iSup (fun j : t ↦ FiniteVectors.orbitSpan σ (lift j)) i
      ((FiniteVectors.orbitSubrepresentation σ (lift i)).apply_mem_toSubmodule k hx)
  have (i : t) : FiniteDimensional ℂ (FiniteVectors.orbitSpan σ (lift i)) :=
    (FiniteVectors.isFiniteVector_map_iff T hinj (lift i)).mp (ht i.property)
  let : FiniteDimensional ℂ U := Submodule.finiteDimensional_iSup _
  let C := Submodule.span 𝔘 (U : Set P)
  have hC (k : K) (w : P) (hw : w ∈ C) : σ k w ∈ C := by
    induction hw using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (hU k hx)
    | zero => simp
    | add x y _ _ hx hy => exact map_add (σ k) x y ▸ C.add_mem hx hy
    | smul z x _ hx =>
      have h := π.compactFiniteSmoothAction_enveloping I k z x
      change σ k (z • x) = adjointEnveloping I (k : G) z • σ k x at h
      rw [h]
      exact C.smul_mem _ hx
  let W : Subrepresentation π.restrictToCompact :=
    { toSubmodule := (C.restrictScalars ℂ).map L
      apply_mem_toSubmodule := by
        rintro k _ ⟨w, hw, rfl⟩
        exact ⟨σ k w, hC k w hw, rfl⟩ }
  have hfin : ∀ w ∈ W.toSubmodule, FiniteVectors.IsFiniteVector π.restrictToCompact w := by
    rintro _ ⟨w, _, rfl⟩
    exact w.property
  have hLie : π.IsCompactFiniteLieStable I W := by
    refine ⟨hfin, fun X _ ↦ ?_⟩
    rintro ⟨w, hw, rfl⟩
    let z := UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X)
    refine ⟨z • w, C.smul_mem z hw, ?_⟩
    change (SmoothVectorManifold.envelopingAction I π.action z w.val : π.Space) =
      lieDerivative I π.action X w.val
    simpa only [one_smul, z] using SmoothVectorManifold.envelopingAction_ι_tmul I π.action 1 X w.val
  have hW : W.toSubmodule.topologicalClosure = ⊤ := by
    apply htgen _ (Submodule.isClosed_topologicalClosure _)
    · exact fun g hg w hw ↦ hLie.apply_mem_closure_connectedComponent I π ν μ hg hw
    · intro w hw
      let i : t := ⟨w, hw⟩
      apply Submodule.le_topologicalClosure
      refine ⟨lift i, Submodule.subset_span ?_, rfl⟩
      have hi := FiniteVectors.self_mem_orbitSpan σ (lift i)
      exact le_iSup (fun j : t ↦ FiniteVectors.orbitSpan σ (lift j)) i hi
  have htop : C = ⊤ := by
    apply top_unique
    intro w _
    have hmem : L w ∈ W.toSubmodule := mem_compactSubrepresentation_of_mem_closure
      K π.action π.continuous_action ν π.admissible W hfin (by rw [hW]; trivial) w.property
    obtain ⟨y, hy, he⟩ := hmem
    exact (hinj he) ▸ hy
  exact ⟨⟨U, fun k _ hx ↦ hU k hx⟩, inferInstance, htop⟩

include ν μ in
/-- If the ambient group has finitely many connected components, the
compact-finite module is finitely generated over the complex enveloping
algebra. -/
theorem finite_compactFiniteEnvelopingModule [Finite (ConnectedComponents G)] :
    letI : Module 𝔘 P := π.compactFiniteEnvelopingModule I
    Module.Finite 𝔘 P := by
  let : Module 𝔘 P := π.compactFiniteEnvelopingModule I
  let : IsScalarTower ℂ 𝔘 P := π.isScalarTower_compactFiniteEnvelopingModule I
  obtain ⟨U, hU, hgen⟩ := π.exists_finiteDimensional_compactSubmodule_spans I ν μ
  obtain ⟨b, hb⟩ := (Module.Finite.iff_fg.mp hU)
  refine Module.Finite.of_fg_top ⟨b, top_unique ?_⟩
  rw [← hgen]
  refine Submodule.span_le.mpr fun x hx ↦ ?_
  have hx' : x ∈ Submodule.span ℂ (b : Set P) := by rwa [hb]
  exact Submodule.span_le_restrictScalars ℂ 𝔘 (b : Set P) hx'

end Langlands.Archimedean.IrreducibleUnitaryHilbertRepresentation
