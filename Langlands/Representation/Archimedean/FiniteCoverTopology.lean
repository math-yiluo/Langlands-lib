import Langlands.Representation.Archimedean.CoverOppositeModularMeasure

/-! # Local compactness and countability of finite central covers -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Set Topology Langlands.Archimedean

section Covering

variable {G E : Type*} [Group G] [TopologicalSpace G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {p : E →* G}

/-- An open partial homeomorphism of the covering map at `x`. -/
def IsFiniteCentralCover.localChart (hp : IsFiniteCentralCover p) (x : E) :
    OpenPartialHomeomorph E G :=
  (hp.isLocalHomeomorph x).choose

omit [IsTopologicalGroup E] in
theorem IsFiniteCentralCover.localChart_spec (hp : IsFiniteCentralCover p) (x : E) :
    x ∈ (hp.localChart x).source ∧ (p : E → G) = hp.localChart x :=
  (hp.isLocalHomeomorph x).choose_spec

omit [IsTopologicalGroup E] in
/-- Local compactness transfers through the local homeomorphisms of a central cover. -/
theorem IsFiniteCentralCover.locallyCompactSpace [LocallyCompactSpace G]
    (hp : IsFiniteCentralCover p) : LocallyCompactSpace E := by
  refine ⟨fun x U hU => ?_⟩
  let e := hp.localChart x
  have hx : x ∈ e.source := (hp.localChart_spec x).1
  let : LocallyCompactSpace e.target := e.open_target.locallyCompactSpace
  let : LocallyCompactSpace e.source :=
    e.toHomeomorphSourceTarget.locallyCompactSpace_iff.mpr inferInstance
  have hpre : Subtype.val ⁻¹' U ∈ 𝓝 (⟨x, hx⟩ : e.source) :=
    continuous_subtype_val.continuousAt hU
  obtain ⟨C, hCx, hCU, hC⟩ := local_compact_nhds hpre
  exact ⟨Subtype.val '' C, e.open_source.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr hCx,
    image_subset_iff.mpr hCU, hC.image continuous_subtype_val⟩

/-- Pulling a countable compact cover back to a finite central cover makes
the total space Lindelöf. A countable subcover of its open charts then gives
second countability. -/
theorem IsFiniteCentralCover.secondCountableTopology [SigmaCompactSpace G]
    [SecondCountableTopology G] (hp : IsFiniteCentralCover p) : SecondCountableTopology E := by
  let : SigmaCompactSpace E :=
    ⟨⟨fun n => p ⁻¹' compactCovering G n,
      fun n => hp.isProperMap.isCompact_preimage (isCompact_compactCovering G n),
      by rw [← preimage_iUnion, iUnion_compactCovering, preimage_univ]⟩⟩
  let e := hp.localChart
  obtain ⟨I, hI, hcov⟩ := isLindelof_univ.elim_countable_subcover
    (fun x => (e x).source) (fun x => (e x).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x, (hp.localChart_spec x).1⟩)
  let : Countable I := hI.to_subtype
  let : ∀ i : I, SecondCountableTopology (e i.val).source :=
    fun i => (e i.val).toHomeomorphSourceTarget.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun i : I => (e i.val).source) (fun i => (e i.val).open_source) ?_
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (mem_univ x))
  obtain ⟨hiI, hx⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨⟨i, hiI⟩, hx⟩

end Covering

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G)

/-- The maximal compact subgroup lifts to a compact subgroup under a finite central cover. -/
theorem RealReductiveGroup.isCompact_coverMaximalCompact (hp : IsFiniteCentralCover p) :
    IsCompact (R.coverMaximalCompact p : Set E) :=
  hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact

variable {R} (P : ParabolicPair R)

omit [IsTopologicalGroup E] in
/-- The lifted contracting parabolic inherits local compactness as a closed subgroup. -/
theorem ParabolicPair.locallyCompactSpace_coverContractingParabolic [LocallyCompactSpace E]
    (hp : IsFiniteCentralCover p) : LocallyCompactSpace (P.coverContractingParabolic p) :=
  (P.isClosed_coverContractingParabolic p hp).locallyCompactSpace

/-- In a minimal pair the lift of the compact Levi is compact as a subgroup
of the lifted maximal compact. -/
theorem ParabolicPair.isCompact_coverM_comap_coverMaximalCompact
    (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P) :
    IsCompact ((P.coverM p).comap (R.coverMaximalCompact p).subtype :
      Set (R.coverMaximalCompact p)) := by
  let : T2Space G := R.t2Space
  let : T2Space E := hp.t2Space
  let : CompactSpace (R.coverMaximalCompact p) :=
    isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  exact ((P.isCompact_coverM_of_minimal p hp hP).isClosed.preimage continuous_subtype_val).isCompact

end Langlands.RealReductive
