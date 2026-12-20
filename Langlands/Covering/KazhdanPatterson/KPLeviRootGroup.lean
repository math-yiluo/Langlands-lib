import Langlands.Covering.KazhdanPatterson.KPLeviAdelicGeneration
import Langlands.Covering.KazhdanPatterson.KPLeviCompactParameter
import Langlands.Group.GL.ParabolicQuotient

/-! # Locally compact groups of determinant roots for the covered Levi -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory _root_.MeasureTheory.Measure Global GeneralLinear NumberField
open Covering.GenuineAutomorphic KTheory
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ r c) (B : BlockShape r)
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "M" => coveredLevi P B
local notation "G" => coveredBlock P B
local notation "N" => coveredBlockPowerSubgroup P B n
local notation "X" => fun i => C.inRank (B.size i)

/-- A covered block element with a chosen idele root of its determinant. -/
def blockRootGroup (i : Fin B.length) : Subgroup ((G) i × Ideles K) :=
  ((powMonoidHom (α := Ideles K) n).comp (MonoidHom.snd _ _)).eqLocus
    ((determinant.comp (coveredBlockProjection P B i)).comp (MonoidHom.fst _ _))

/-- Forget the choice of root. -/
def blockRootProjection (i : Fin B.length) : C.blockRootGroup B i →* (N) i :=
  ((MonoidHom.fst _ _).comp (C.blockRootGroup B i).subtype).codRestrict ((N) i)
    (fun x => ⟨x.val.2,x.property⟩)

theorem surjective_blockRootProjection (i : Fin B.length) :
    Function.Surjective (C.blockRootProjection B i) := by
  rintro ⟨g,t,ht⟩
  exact ⟨⟨(g,t),ht⟩,rfl⟩

theorem continuous_blockRootProjection (i : Fin B.length) :
    letI := C.topology
    letI := C.datum.adelicTopology
    Continuous (C.blockRootProjection B i) := by
  let := C.topology
  let := C.datum.adelicTopology
  exact (continuous_fst.comp continuous_subtype_val).subtype_mk _

theorem blockRootGroup_topology (hr : 0 < r) (i : Fin B.length) :
    letI := C.topology
    letI := C.datum.adelicTopology
    T2Space (C.blockRootGroup B i) ∧ LocallyCompactSpace (C.blockRootGroup B i) ∧
      SecondCountableTopology (C.blockRootGroup B i) := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  let := ((X) i).topology
  let := ((X) i).group
  let := ((X) i).datum.adelicTopology
  let e := (C.fullBlockHomeomorph B X hr i).toHomeomorph
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ht, hl, hsc, -⟩ := ((X) i).tensorTopology (B.positive i).ne'
  have : T2Space ((G) i) := e.symm.isEmbedding.t2Space
  have : SecondCountableTopology ((G) i) := e.symm.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace ((G) i) := e.symm.isClosedEmbedding.locallyCompactSpace
  have := adeles_t2Space K
  have := adeles_locallyCompactSpace K
  have := adeles_secondCountableTopology K
  have : LocallyCompactSpace (Ideles K) := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  have : SecondCountableTopology (Adeles K)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  have : SecondCountableTopology (Ideles K) := Units.isEmbedding_embedProduct.secondCountableTopology
  have hp := continuous_coveredBlockProjection B i
    (kpNumberFieldAdelicProjection_continuous C.datum C.levels C.proj)
  have hd : Continuous (determinant.comp (coveredBlockProjection P B i)) :=
    (AdelicGL.determinant K (B.size i)).continuous.comp hp
  have hc : IsClosed (C.blockRootGroup B i : Set ((G) i × Ideles K)) :=
    isClosed_eq (continuous_snd.pow n) (hd.comp continuous_fst)
  exact ⟨inferInstance,hc.locallyCompactSpace,Topology.IsEmbedding.subtypeVal.secondCountableTopology⟩

theorem coveredLevi_topology (hr : 0 < r) :
    letI := C.topology
    letI := C.datum.adelicTopology
    T2Space M ∧ LocallyCompactSpace M ∧ SecondCountableTopology M := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ht, hl, hsc, -⟩ := C.tensorTopology hr.ne'
  have := adeles_t2Space K
  have hcl := (B.isClosed_leviSubgroup (Adeles K)).preimage
    (kpNumberFieldAdelicProjection_continuous C.datum C.levels C.proj)
  exact ⟨inferInstance,hcl.locallyCompactSpace,Topology.IsEmbedding.subtypeVal.secondCountableTopology⟩

/-- Compact integrated action on the covered Levi simultaneously supplies the
compact test for all the determinant-power blocks. -/
theorem compactBlockTest_of_integrated (hr : 0 < r) (h1 : KPMezoAssumptionOne n r c)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    {ρ : Representation ℂ M E} {hn : ∀ g x, ‖ρ g x‖ = ‖x‖} :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI : MeasurableSpace M := borel _
    ∀ {hm : ∀ x, StronglyMeasurable fun g => ρ g x} {μ : Measure M} [IsHaarMeasure μ],
      HasCompactIntegratedAction ρ hn hm μ → (∀ x, Continuous fun g => ρ g x) →
      HasCompactBlockTest (fun i => ρ.comp (C.powerBlockInclusion B i)) := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  let : MeasurableSpace M := borel _
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨ht,hl,hs⟩ := C.coveredLevi_topology B hr
  have : ∀ i, T2Space (C.blockRootGroup B i) := fun i => (C.blockRootGroup_topology B hr i).1
  have : ∀ i, LocallyCompactSpace (C.blockRootGroup B i) := fun i => (C.blockRootGroup_topology B hr i).2.1
  have : ∀ i, SecondCountableTopology (C.blockRootGroup B i) := fun i => (C.blockRootGroup_topology B hr i).2.2
  intro hm μ hμ hT hρ
  exact blockCentralizerProduct.compactBlockTest (C.powerBlockProduct B)
    (C.surjective_enlargedPowerProduct B hr h1) (j := C.powerBlockInclusion B)
    (C.powerBlockProduct_mulSingle B) (fun _ => continuous_subtype_val.comp continuous_subtype_val)
    (C.blockRootProjection B) (C.continuous_blockRootProjection B) (C.surjective_blockRootProjection B)
    hT hρ

end Langlands.KazhdanPatterson.KPTraceCoverData
