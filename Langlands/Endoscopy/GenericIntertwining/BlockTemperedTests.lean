import Langlands.Endoscopy.GenericIntertwining.BlockPairForm
import Langlands.Endoscopy.GenericIntertwining.BlockSliceChart
import Langlands.Endoscopy.GenericIntertwining.BlockJacquetProof.TensorGrowth
import Langlands.Endoscopy.GenericIntertwining.BlockJacquetProof.Multiplicity
import Langlands.Endoscopy.GenericIntertwining.BlockJacquetProof.CellSection

/-! # Product forms and compact Jacquet tests for tempered blocks -/

noncomputable section

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Endoscopy.GenericIntertwining.BlockLine

open GeneralLinear NormalizedIntertwining HarmonicAnalysis BlockModels Whittaker MeasureTheory
open Jacquet.Localization Plancherel

universe u v

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

variable {N : ℕ} {B : BlockShape N} {ψ : UnitaryAdditiveCharacter F.Carrier}
local notation "T₀" => F.canonicalTopologicalData

/-- Factor the nonzero Levi form by multiplicity one in each tensor slot. -/
theorem productWhittakerForm_of_tempered {π : Blocks.{u,v} T₀ B}
    {ω : Module.Dual ℂ (BlockTensor T₀ B π)}
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (hn : ω ≠ 0)
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor T₀ B π 0).representation) :
    ProductWhittakerForm (π := π) ψ ω := by
  classical
  choose ℓ D hspan hgrowth using fun i => exists_block_functional F ψ (π i).representation
    (hπ i).2.isAdmissible (hπ i).1
  obtain ⟨c, hc⟩ := exists_multilinear_eq_prod (ω.compMultilinearMap (PiTensorProduct.tprod ℂ)) ℓ
    fun x i => hspan i _ (slot_mem_functionals F B π ψ ω hω x i)
  refine ⟨c, ℓ, ?_, hc⟩
  intro i
  obtain ⟨l, hl⟩ := hasFunctional_block F B π ψ ω hn hω i
  obtain ⟨a, ha⟩ := hspan i l.val l.property
  have hne : a ≠ 0 := fun h => hl (ha.trans (by rw [h, zero_smul]))
  have he : ℓ i = a⁻¹ • l.val := by rw [ha, inv_smul_smul₀ hne]
  rw [he]
  exact Submodule.smul_mem _ _ l.property

local instance testFieldMeasure : MeasurableSpace F.Carrier := borel _
local instance testFieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
local instance testCountable : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier
local instance testGLMeasure (n : ℕ) : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
local instance testGLBorel (n : ℕ) : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩

variable {μ : Measure F.Carrier} [μ.IsAddHaarMeasure]
  {π : Blocks.{u,max u v} F.canonicalTopologicalData B}
  {ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π)}
  {Ω : Functionals.{u,v} (B := B) ψ π} {s : Fin B.length → ℂ}

/-- The sections with compactly supported scalar Jacquet restriction. -/
def compactCellSections (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : Measure F.Carrier)
    [μ.IsAddHaarMeasure] (ω : Module.Dual ℂ (BlockTensor T₀ B π)) (s : Fin B.length → ℂ) :
    Submodule ℂ (induced T₀ B π s) where
  carrier := {f | HasCompactSupport (cellRestriction ψ μ ω f)}
  zero_mem' := by
    change HasCompactSupport (cellIntegrand F B π μ ψ ω s (source F B π s 0))
    rw [map_zero, cellIntegrand_zero]
    exact HasCompactSupport.zero
  add_mem' := by
    intro f g hf hg
    change HasCompactSupport (cellIntegrand F B π μ ψ ω s (source F B π s (f + g)))
    rw [map_add, cellIntegrand_add]
    exact HasCompactSupport.add hf hg
  smul_mem' := by
    intro c f hf
    change HasCompactSupport (cellIntegrand F B π μ ψ ω s (source F B π s (c • f)))
    rw [map_smul, cellIntegrand_smul]
    exact HasCompactSupport.comp_left hf (g := fun z : ℂ => c • z) (smul_zero _)

theorem compactCellSections_stable
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor T₀ B π 0).representation)
    (a : upperUnipotent N F.Carrier) (f : induced T₀ B π s)
    (hf : f ∈ compactCellSections (π := π) ψ μ ω s) :
    (induced T₀ B π s).representation a f ∈ compactCellSections (π := π) ψ μ ω s := by
  let e : B.reverse.unipotentSubgroup F.Carrier ≃ₜ B.reverse.unipotentSubgroup F.Carrier :=
    (HaarModulus.normalizerConj _ (shiftConj F B a)).toHomeomorph.trans
      (Homeomorph.mulRight ⟨_, reverseRadicalPart_mem F B a⟩)
  have he : cellRestriction ψ μ ω ((induced T₀ B π s).representation a f) =
      (fun z : ℂ => (entrywiseCharacter ψ.complex N a : ℂ) * z) ∘
        (cellRestriction ψ μ ω f ∘ e) := by
    funext n
    have h : source F B π s ((induced T₀ B π s).representation a f) =
        (standard F B).ind (leviAction F B π s) a (source F B π s f) :=
      (source F B π s).toIntertwiningMap.isIntertwining _ _ a.val f
    unfold cellRestriction
    rw [h]
    exact integrand_ind F B π μ ψ ω hω s (source F B π s f) a n
  change HasCompactSupport (cellRestriction ψ μ ω ((induced T₀ B π s).representation a f))
  rw [he]
  exact (HasCompactSupport.comp_homeomorph hf e).comp_left (mul_zero _)

/-- A nonzero Jacquet evaluation on a compact test at any parameter. -/
theorem exists_compactCell_test (hn : ω ≠ 0) (hΩ : JacquetFamily F B π ψ μ ω Ω)
    (s : Fin B.length → ℂ) :
    ∃ f ∈ compactCellSections (π := π) ψ μ ω s, (jacquetForm Ω s).val f ≠ 0 := by
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hn
  obtain ⟨b, hb⟩ := exists_inducedCellSection F B ψ π x
  let f := extendParameterEquiv π 0 s b
  have hf : HasCompactSupport (cellRestriction ψ μ ω f) := by
    change HasCompactSupport (cellIntegrand F B π μ ψ ω s (source F B π s f))
    rw [cellIntegrand_eq_indicator F B ψ π μ ω _ x (hb s)]
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_cellSubgroup F B ψ)
    intro n h
    by_contra hn
    exact h (Set.indicator_of_notMem hn _)
  refine ⟨f, hf, ?_⟩
  have hi := hasIntegral_of_eval_cell F B ψ π μ ω _ x (hb s)
  have he := (JacquetFamily.integral_of_compactSupport hΩ f hf).2.symm.trans hi.2
  change (Ω s).val (source F B π s f) ≠ 0
  rw [he]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (cellSubgroup_measureReal_pos F B ψ μ).ne') hx

/-- Compact Jacquet tests detect every Whittaker functional for irreducible tempered blocks. -/
theorem testsOnCell_of_tempered
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (hn : ω ≠ 0)
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor T₀ B π 0).representation)
    (hΩ : JacquetFamily F B π ψ μ ω Ω) (s : Fin B.length → ℂ) :
    TestsOnCell.{u,v} (π := π) ψ μ ω s := by
  refine ⟨compactCellSections (π := π) ψ μ ω s,
    ⟨compactCellSections_stable (π := π) hω, ?_⟩, fun _ hf => hf⟩
  intro L hL
  by_contra hne
  obtain ⟨f, hf, htest⟩ := exists_compactCell_test (π := π) hn hΩ s
  have hrel := ker_le_relations F B π ψ hπ ω hn hω s L hne
  have hker := (relations_le_ker_iff (induced T₀ B π s).representation
    (upperUnipotent N F.Carrier) (entrywiseCharacter ψ.complex N) (jacquetForm Ω s).val).2
    (jacquetForm Ω s).property
  exact htest (hker (hrel (LinearMap.mem_ker.mpr (hL f hf))))

end Langlands.Endoscopy.GenericIntertwining.BlockLine
