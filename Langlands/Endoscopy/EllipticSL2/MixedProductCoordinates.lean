import Langlands.Endoscopy.EllipticSL2.MixedProductImage
import Langlands.HarmonicAnalysis.Distribution.ClosedRestrictionProof
import Langlands.HarmonicAnalysis.SchwartzBruhatPiTensor

/-! # Finite torus products and ambient Schwartz–Bruhat tests -/

noncomputable section
open scoped QuadraticAlgebra Topology
open Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence
open Langlands.Global Langlands.Global.CompletionPadic

namespace Langlands.Endoscopy.EllipticSL2
set_option autoImplicit false

namespace FiniteSheets
section
variable {p : ℕ} [Fact p.Prime]

private local instance (F : PadicField.{0} p) : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
private local instance (F : PadicField.{0} p) : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
private local instance (F : PadicField.{0} p) : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
private local instance (F : PadicField.{0} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier
attribute [local instance] LocalGalois.localNormedField
attribute [local instance high] torusTopology

private local instance (F : PadicField.{0} p) : ProperSpace F.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F.Carrier

variable (F : PadicField.{0} p) (b : F.Carrier)

@[instance_reducible] def pointTopology : TopologicalSpace (Torus b) := torusTopology b

theorem compact_point [Fact (¬ IsSquare b)] : CompactSpace (Torus b) := torus_compact b

end

variable {K : Type} [Field K] [NumberField K] (v : FinitePlace K) (d : K)

@[instance_reducible] def topologyAt : TopologicalSpace (Torus (radicand v d)) :=
  pointTopology (padicField v) (radicand v d)

attribute [local instance high] topologyAt

theorem compact_atPlace [Fact (¬ IsSquare (radicand v d))] :
    CompactSpace (Torus (radicand v d)) :=
  compact_point (padicField v) _

theorem embedding_atPlace [Fact (¬ IsSquare (radicand v d))] :
    Topology.IsEmbedding (Cayley.coords (d := radicand v d)) := by
  let P (t : TopologicalSpace (FiniteCompletion K v)) : Prop :=
    letI := t
    Topology.IsEmbedding (Cayley.coords (d := radicand v d))
  exact (congrArg P (completion_topology_eq v)).mpr (coords_embedding (padicField v) _)

end FiniteSheets

namespace RealSheets.ProductRows.Arithmetic.Mixed
attribute [local instance high] FiniteSheets.topologyAt
attribute [local instance] FiniteSheets.compact_atPlace

variable {K : Type} [Field K] [NumberField K] {d : K} {S : Finset (FinitePlace K)}

/-- Pure tensor on the full product of the finite tori. -/
def tensor (g : TorusTests d S) : SchwartzBruhat (FinitePoints d S) :=
  SchwartzBruhat.piTensor (X := fun v : S => Torus (FiniteSheets.radicand v.val d)) g

theorem tensor_apply (g : TorusTests d S) (w : FinitePoints d S) :
    tensor g w = finiteValue g w := rfl

variable [∀ v : S, Fact (¬ IsSquare (FiniteSheets.radicand v.val d))]

theorem compact_finitePoints : CompactSpace (FinitePoints d S) := by
  let : ∀ v : S, CompactSpace (Torus (FiniteSheets.radicand v.val d)) :=
    fun v => FiniteSheets.compact_atPlace _ _
  infer_instance

theorem localCoords_closedEmbedding :
    Topology.IsClosedEmbedding (localCoords (d := d) (S := S)) := by
  let := compact_finitePoints (d := d) (S := S)
  refine Continuous.isClosedEmbedding (continuous_pi fun v => ?_) ?_
  · exact (FiniteSheets.embedding_atPlace v.val d).continuous.comp (continuous_apply v)
  · exact fun x y h => funext fun v => Cayley.coords_injective _ (congrFun h v)

theorem exists_extension (g : TorusTests d S) :
    ∃ F : SchwartzBruhat (Coordinates S), ∀ w : FinitePoints d S,
      F (localCoords w) = finiteValue g w := by
  let : ∀ v : FinitePlace K, LocallyCompactSpace (FiniteCompletion K v) := fun v =>
    (isCompact_adicCompletionIntegers K v).locallyCompactSpace_of_mem_nhds_of_addGroup
      ((Valued.isOpen_valuationSubring _).mem_nhds (v.adicCompletionIntegers K).zero_mem)
  let : ∀ v : FinitePlace K, TotallyDisconnectedSpace (FiniteCompletion K v) :=
    fun _ => inferInstance
  let h := localCoords_closedEmbedding (d := d) (S := S)
  let e := h.isEmbedding.toHomeomorph
  let := compact_finitePoints (d := d) (S := S)
  let := e.compactSpace
  let f : SchwartzBruhat (Set.range (localCoords (d := d) (S := S))) :=
    ⟨(tensor g).val ∘ e.symm, (tensor g).locallyConstant.comp_continuous e.symm.continuous,
      HasCompactSupport.of_compactSpace _⟩
  obtain ⟨F, hF⟩ := SchwartzBruhat.closedRestrictionSurjective _ _ h.isClosed_range f
  refine ⟨F, fun w => ?_⟩
  change SchwartzBruhat.restrictClosed h.isClosed_range F (e w) = finiteValue g w
  rw [hF]
  change tensor g (e.symm (e w)) = _
  rw [e.symm_apply_apply, tensor_apply]

/-- A choice of extension for all finite products, independent of the sampling window. -/
def ambient (g : TorusTests d S) : SchwartzBruhat (Coordinates S) :=
  (exists_extension g).choose

theorem ambient_apply (g : TorusTests d S) (w : FinitePoints d S) :
    ambient g (localCoords w) = finiteValue g w :=
  (exists_extension g).choose_spec w

theorem exists_expansion (f : SchwartzBruhat (FinitePoints d S)) :
    ∃ q : TorusTests d S →₀ ℂ, ∀ w,
      Finsupp.linearCombination ℂ (fun g : TorusTests d S => finiteValue g w) q = f w := by
  let : ∀ v : S, T2Space (Torus (FiniteSheets.radicand v.val d)) :=
    fun v => (FiniteSheets.embedding_atPlace v.val d).t2Space
  have hs : f ∈ Submodule.span ℂ (Set.range (tensor (d := d) (S := S))) := by
    change f ∈ Submodule.span ℂ (Set.range (SchwartzBruhat.piTensor
      (X := fun v : S => Torus (FiniteSheets.radicand v.val d))))
    rw [SchwartzBruhat.span_piTensor]
    exact Submodule.mem_top
  obtain ⟨q, hq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hs
  refine ⟨q, fun w => ?_⟩
  rw [← hq]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul,
    Finset.sum_apply, Pi.smul_apply, tensor_apply]

theorem exists_restriction (F : SchwartzBruhat (Coordinates S)) :
    ∃ q : TorusTests d S →₀ ℂ, ∀ w,
      Finsupp.linearCombination ℂ (fun g : TorusTests d S => finiteValue g w) q = F (localCoords w) := by
  let := compact_finitePoints (d := d) (S := S)
  exact exists_expansion (d := d) (S := S)
    ⟨F.val ∘ localCoords, F.locallyConstant.comp_continuous localCoords_closedEmbedding.continuous,
      HasCompactSupport.of_compactSpace _⟩

end RealSheets.ProductRows.Arithmetic.Mixed
end Langlands.Endoscopy.EllipticSL2
