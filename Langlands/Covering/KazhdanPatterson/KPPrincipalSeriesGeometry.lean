import Langlands.Covering.KazhdanPatterson.GenuinePrincipalSeries
import Langlands.AllField.Representation.Parabolic.QuotientCompactProof
import Langlands.AllField.Representation.Whittaker.UnipotentOrbitProof
import Langlands.AllField.Group.GL.UpperUnipotentCompactContainmentProof
import Langlands.Representation.Whittaker.NonOpenCharacterProof
import Langlands.Representation.Whittaker.OpenStabilizer
import Langlands.Representation.Geometric.ClosedSubgroupOrbitOrdering
import Langlands.Representation.Geometric.OrbitRepresentatives
import Langlands.Representation.Twist.ContinuousCharacterProof
import Langlands.Topology.Nonarchimedean.Subgroup
import Langlands.Topology.CompactOpen.NeighborhoodBasis
import Langlands.Representation.Twist.SmoothProof
import Langlands.Representation.Smooth.Transfer.PullbackProof
import Langlands.Representation.Jacquet.LocalizationExactnessStatement
import Langlands.Covering.KazhdanPatterson.ContinuousUnipotentSplittings
import Langlands.GroupTheory.NilpotentPowerSection
import Mathlib.Topology.Algebra.Group.OpenMapping
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure

/-! # Double cosets of the lifted Borel and the lifted upper unipotent group in a cover of `GL` -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape upperUnipotent permutation)
open NormalizedTwoCocycle.Extension (projection projection_surjective sectionMap
  projection_sectionMap)
open HarmonicAnalysis (UnitaryAdditiveCharacter)

attribute [local instance] trivialCoefficientAction

universe uE uG uF uV

section Generic

variable {E : Type uE} {G : Type uG} [Group E] [Group G] [TopologicalSpace E]
  [TopologicalSpace G] [IsTopologicalGroup E] [IsTopologicalGroup G]

/-- Under a continuous open surjective homomorphism with finite kernel from a locally compact
group to a Hausdorff group, the preimage of a compact set is compact: a compact set is covered
by finitely many translates of the image of a compact identity neighbourhood `W`, so its
preimage lies in finitely many translates of `W`. -/
theorem isCompact_preimage_of_finite_ker [LocallyCompactSpace E] [T2Space G] (q : E →* G)
    (hq : Continuous q) (ho : IsOpenMap q) (hs : Function.Surjective q)
    (hk : (q.ker : Set E).Finite) {K : Set G} (hK : IsCompact K) : IsCompact (q ⁻¹' K) := by
  classical
  obtain ⟨W, hW, hW1⟩ := exists_compact_mem_nhds (1 : E)
  have hV : (interior (q '' interior W)).Nonempty := by
    rw [(ho _ isOpen_interior).interior_eq]
    exact ⟨1, 1, mem_interior_iff_mem_nhds.mpr hW1, map_one q⟩
  obtain ⟨t, ht⟩ := compact_covered_by_mul_left_translates hK hV
  choose l hl using hs
  let S : Set E := ⋃ g ∈ t, ⋃ z ∈ (q.ker : Set E), (fun y => (l g)⁻¹ * z * y) '' W
  have hS : IsCompact S :=
    t.finite_toSet.isCompact_biUnion fun g _ => hk.isCompact_biUnion fun z _ =>
      hW.image (continuous_const.mul continuous_id)
  refine hS.of_isClosed_subset (hK.isClosed.preimage hq) ?_
  intro x hx
  obtain ⟨g, hg, hgx⟩ := Set.mem_iUnion₂.mp (ht hx)
  obtain ⟨w, hw, hwx⟩ := hgx
  have hz : l g * x * w⁻¹ ∈ q.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hl, hwx, mul_inv_cancel]
  refine Set.mem_iUnion₂.mpr ⟨g, hg, Set.mem_iUnion₂.mpr ⟨_, hz, w, interior_subset hw, ?_⟩⟩
  group

/-- The source of such a homomorphism to a sigma-compact group is sigma-compact. -/
theorem sigmaCompactSpace_of_finite_ker [LocallyCompactSpace E] [T2Space G]
    [SigmaCompactSpace G] (q : E →* G) (hq : Continuous q) (ho : IsOpenMap q)
    (hs : Function.Surjective q) (hk : (q.ker : Set E).Finite) : SigmaCompactSpace E :=
  ⟨⟨fun k => q ⁻¹' compactCovering G k,
    fun k => isCompact_preimage_of_finite_ker q hq ho hs hk (isCompact_compactCovering G k),
    by rw [← Set.preimage_iUnion, iUnion_compactCovering, Set.preimage_univ]⟩⟩

/-- If a compact set of `G` maps onto `P \ G`, then `q⁻¹ P \ E` is compact. -/
theorem compactSpace_leftQuotient_comap [LocallyCompactSpace E] [T2Space G] (q : E →* G)
    (hq : Continuous q) (ho : IsOpenMap q) (hs : Function.Surjective q)
    (hk : (q.ker : Set E).Finite) (P : Subgroup G) {K : Set G} (hK : IsCompact K)
    (hKP : Induction.quotientMap P '' K = Set.univ) :
    CompactSpace (Induction.LeftQuotient (P.comap q)) := by
  refine ⟨?_⟩
  have hc := (isCompact_preimage_of_finite_ker q hq ho hs hk hK).image
    (continuous_quotient_mk' (s := QuotientGroup.rightRel (P.comap q)))
  convert hc using 1
  refine (Set.eq_univ_of_forall fun x => ?_).symm
  induction x using Quotient.inductionOn with
  | h g =>
    have hg : Induction.quotientMap P (q g) ∈ Induction.quotientMap P '' K := by
      rw [hKP]
      exact Set.mem_univ _
    obtain ⟨k, hk, hkg⟩ := hg
    obtain ⟨y, rfl⟩ := hs k
    refine ⟨y, hk, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
    have h : q g * (q y)⁻¹ ∈ P := QuotientGroup.rightRel_apply.mp (Quotient.exact hkg)
    change q (g * y⁻¹) ∈ P
    rwa [map_mul, map_inv]

end Generic

section TripleProjection

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [SigmaCompactSpace G]

/-- In a sigma-compact locally compact group, the projection `P → M` of a closed
decomposition `P = MU` is continuous. The composite `M → P → P / U` is a continuous bijective
homomorphism from a sigma-compact group onto a locally compact Hausdorff group, hence open by
the open mapping theorem, and the projection factors through its inverse. -/
theorem continuous_triple_projection [IsTopologicalGroup G] (T : ClosedSemidirect.Triple G) :
    Continuous T.projection := by
  let N : Subgroup T.P := T.projection.ker
  have : LocallyCompactSpace T.P := T.closed_P.locallyCompactSpace
  have : SigmaCompactSpace T.M := T.closed_M.sigmaCompactSpace
  have : IsClosed (N : Set T.P) := by
    have hN : (N : Set T.P) = Subtype.val ⁻¹' (T.U : Set G) :=
      Set.ext fun p => T.projection_eq_one_iff p
    rw [hN]
    exact T.closed_U.preimage continuous_subtype_val
  let f : T.M →* T.P ⧸ N := (QuotientGroup.mk' N).comp T.sectionM
  have hmk (p : T.P) : (p : T.P ⧸ N) = f (T.projection p) := by
    refine QuotientGroup.eq.mpr ?_
    change T.projection (p⁻¹ * T.sectionM (T.projection p)) = 1
    rw [map_mul, map_inv, T.projection_sectionM, inv_mul_cancel]
  have hsurj : Function.Surjective f := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H p => exact ⟨T.projection p, (hmk p).symm⟩
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro m hm
    have h : T.sectionM m ∈ N := (QuotientGroup.eq_one_iff (T.sectionM m)).mp hm
    rwa [MonoidHom.mem_ker, T.projection_sectionM] at h
  have hcont : Continuous f :=
    QuotientGroup.continuous_mk.comp (continuous_subtype_val.subtype_mk fun m => T.M_le_P m.2)
  have hopen : IsOpenMap f := f.isOpenMap_of_sigmaCompact hsurj hcont
  refine continuous_def.mpr fun O hO => ?_
  have hpre : T.projection ⁻¹' O = ((↑) : T.P → T.P ⧸ N) ⁻¹' (f '' O) := by
    ext p
    rw [Set.mem_preimage, Set.mem_preimage, hmk p, hinj.mem_set_image]
  rw [hpre]
  exact (hopen O hO).preimage QuotientGroup.continuous_mk

/-- With the trivial character of `U`, the normalized inducing representation
`u m ↦ δ^{1/2}(m) ρ(m)` of `P` is smooth whenever `ρ` is. -/
theorem isSmooth_trivialRadicalCharacter_covariance [NonarchimedeanGroup G]
    (T : ClosedSemidirect.Triple G) {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ T.M V) (hρ : IsSmooth ρ) :
    IsSmooth ((ClosedSemidirect.trivialRadicalCharacter T).covariance T.halfModulus ρ) := by
  have hproj := continuous_triple_projection T
  have hker : IsOpen
      (((ClosedSemidirect.trivialRadicalCharacter T).covarianceCharacter T.halfModulus).ker :
        Set T.P) := by
    have h : (((ClosedSemidirect.trivialRadicalCharacter T).covarianceCharacter
        T.halfModulus).ker : Set T.P) = T.projection ⁻¹' (T.halfModulus.ker : Set T.M) := by
      ext p
      change (1 : ℂˣ) * T.halfModulus (T.projection p) = 1 ↔ T.halfModulus (T.projection p) = 1
      rw [one_mul]
    rw [h]
    exact T.isOpen_ker_halfModulus.preimage hproj
  exact (isSmooth_twist_iff _ _ hker).mpr (isSmooth_comp T.projection hproj hρ)

end TripleProjection

section Geometry

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The lifted upper triangular group: the preimage of the upper triangular group. -/
abbrev kpBorel : Subgroup σ.Extension :=
  ((BlockShape.singletons (r + 1)).parabolic F).comap (projection σ)

theorem kpParabolicTriple_singletons_P :
    @ClosedSemidirect.Triple.P σ.Extension _ D.topology
      (kpParabolicTriple σ D hn (BlockShape.singletons (r + 1))) = kpBorel σ :=
  rfl

/-- The section of the projection over the upper unipotent group. -/
abbrev kpUnipotentSection :
    (BlockShape.singletons (r + 1)).unipotentSubgroup F →* σ.Extension :=
  (blockUnipotentSplitting (BlockShape.singletons (r + 1)) n hn (projection σ)
    (projection_surjective σ) σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default.val

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem projection_kpUnipotentSection (u : (BlockShape.singletons (r + 1)).unipotentSubgroup F) :
    projection σ (kpUnipotentSection σ hn u) = u.val :=
  (blockUnipotentSplitting (BlockShape.singletons (r + 1)) n hn (projection σ)
    (projection_surjective σ) σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default.property u

theorem kpWhittakerSubgroup_eq_range :
    kpWhittakerSubgroup σ D hn = (kpUnipotentSection σ hn).range :=
  rfl

theorem kpUnipotentSection_mem (u : (BlockShape.singletons (r + 1)).unipotentSubgroup F) :
    kpUnipotentSection σ hn u ∈ kpWhittakerSubgroup σ D hn :=
  ⟨u, rfl⟩

theorem kpWhittakerSubgroup_le_kpBorel : kpWhittakerSubgroup σ D hn ≤ kpBorel σ := by
  intro x hx
  have h := kpParabolicRadical_projection_mem_upperUnipotent σ D hn _ hx
  exact (BlockShape.singletons_mem_parabolic_iff F _).mpr h.1

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hn in
/-- The kernel of the projection is finite: it is the image of the roots of unity. -/
theorem finite_ker_projection_set : ((projection σ).ker : Set σ.Extension).Finite := by
  have := finite_ker_projection σ hn
  exact Set.toFinite _

include hn in
/-- The quotient of the cover by the lifted Borel is compact. -/
theorem kpCompactSpace_leftQuotient :
    letI : TopologicalSpace σ.Extension := D.topology
    CompactSpace (Induction.LeftQuotient (kpBorel σ)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : LocallyCompactSpace (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let TF : LocalFieldData F := LocalFieldData.ofInstances F
  exact compactSpace_leftQuotient_comap (projection σ) D.continuous_projection
    D.isOpenMap_projection (projection_surjective σ) (finite_ker_projection_set σ hn) _
    (AllField.Parabolic.isCompact_integralRange TF (r + 1))
    (AllField.Parabolic.quotientMap_image_integralRange TF (BlockShape.singletons (r + 1)))

/-- Inverses of lifted permutation matrices classify the double cosets of the lifted Borel and the
lifted upper unipotent group, because the projection identifies these double cosets with the
upper triangular and upper unipotent double cosets of `GL_{r+1}`. -/
theorem kpBruhat_bijective :
    Function.Bijective (fun w : Geometric.MinimalRepresentatives (BlockShape.singletons (r + 1))
        (BlockShape.singletons (r + 1)) =>
      (DoubleCoset.mk (kpBorel σ) (kpWhittakerSubgroup σ D hn)
          (sectionMap σ (permutation (r + 1) F w.val))⁻¹ :
        DoubleCoset.Quotient (kpBorel σ : Set σ.Extension) (kpWhittakerSubgroup σ D hn))) := by
  classical
  obtain ⟨⟨hinj, hsurj⟩, -⟩ := AllField.Whittaker.unipotentOrbit F (LocalFieldData.ofInstances F) r
    (BlockShape.singletons (r + 1))
  constructor
  · intro v w hvw
    obtain ⟨h, hh, k, hk, heq⟩ := DoubleCoset.eq.mp hvw
    apply hinj
    refine DoubleCoset.eq.mpr ⟨projection σ h, hh, projection σ k,
      kpParabolicRadical_projection_mem_upperUnipotent σ D hn _ hk, ?_⟩
    have := congrArg (projection σ) heq
    simpa only [map_mul, map_inv, projection_sectionMap] using this
  · intro y
    rw [← DoubleCoset.out_eq' y]
    set x := y.out
    obtain ⟨w, hw⟩ := hsurj (DoubleCoset.mk ((BlockShape.singletons (r + 1)).parabolic F)
      (upperUnipotent (r + 1) F) (projection σ x))
    obtain ⟨h, hh, k, hk, hx⟩ := DoubleCoset.eq.mp hw
    let k' : (BlockShape.singletons (r + 1)).unipotentSubgroup F :=
      ⟨k, by rw [BlockShape.singletons_unipotentSubgroup]; exact hk⟩
    let k₁ := kpUnipotentSection σ hn k'
    refine ⟨w, DoubleCoset.eq.mpr ⟨x * k₁⁻¹ * sectionMap σ (permutation (r + 1) F w.val), ?_,
      k₁, kpUnipotentSection_mem σ D hn k', by group⟩⟩
    change projection σ (x * k₁⁻¹ * sectionMap σ (permutation (r + 1) F w.val)) ∈
      (BlockShape.singletons (r + 1)).parabolic F
    rw [map_mul, map_mul, map_inv, projection_kpUnipotentSection, projection_sectionMap, hx]
    convert hh using 1
    change h * (permutation (r + 1) F w.val)⁻¹ * k * k⁻¹ * _ = h
    group

/-- An ordering of the double cosets of the lifted Borel and the lifted upper unipotent group,
with open initial unions, whose representatives are the lifted minimal permutation matrices. -/
theorem kpOrbitOrdering :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ (m : ℕ) (s : Geometric.OrderedDoubleCosets (kpBorel σ) (kpWhittakerSubgroup σ D hn) m)
      (e : Fin m ≃ Geometric.MinimalRepresentatives (BlockShape.singletons (r + 1))
        (BlockShape.singletons (r + 1))),
      ∀ i, s.representative i = sectionMap σ (permutation (r + 1) F (e i).val) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : LocallyCompactSpace (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space σ.Extension := D.t2Space
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : SigmaCompactSpace σ.Extension := sigmaCompactSpace_extension σ D hn
  have hbij := kpBruhat_bijective σ D hn
  let : Finite (DoubleCoset.Quotient (kpBorel σ : Set σ.Extension)
      (kpWhittakerSubgroup σ D hn)) := Finite.of_surjective _ hbij.2
  obtain ⟨m, ⟨s⟩⟩ := Geometric.closedSubgroupOrbitOrdering σ.Extension (kpBorel σ)
    (kpWhittakerSubgroup σ D hn) (kpParabolicTriple σ D hn (BlockShape.singletons (r + 1))).closed_P
    (kpParabolicTriple σ D hn (BlockShape.singletons (r + 1))).closed_U inferInstance
  obtain ⟨e, t, ht⟩ := s.classifiedRepresentatives
    (fun w : Geometric.MinimalRepresentatives (BlockShape.singletons (r + 1))
      (BlockShape.singletons (r + 1)) => sectionMap σ (permutation (r + 1) F w.val)) hbij
  exact ⟨m, t, e, ht⟩

/-- The projection of the lifted upper unipotent group onto the upper unipotent group. -/
def kpWhittakerProjection : kpWhittakerSubgroup σ D hn →* upperUnipotent (r + 1) F :=
  ((projection σ).comp (kpWhittakerSubgroup σ D hn).subtype).codRestrict
    (upperUnipotent (r + 1) F)
    (fun x => kpParabolicRadical_projection_mem_upperUnipotent σ D hn _ x.property)

theorem kpWhittakerProjection_val (x : kpWhittakerSubgroup σ D hn) :
    (kpWhittakerProjection σ D hn x : GeneralLinear (r + 1) F) = projection σ x.val :=
  rfl

/-- The canonical section of the projection over the upper unipotent group. -/
def kpWhittakerLift : upperUnipotent (r + 1) F →* kpWhittakerSubgroup σ D hn :=
  ((kpUnipotentSection σ hn).comp
      (MulEquiv.subgroupCongr (BlockShape.singletons_unipotentSubgroup (n := r + 1)
        (R := F))).symm.toMonoidHom).codRestrict _
    (fun _ => kpUnipotentSection_mem σ D hn _)

theorem kpWhittakerProjection_lift (u : upperUnipotent (r + 1) F) :
    kpWhittakerProjection σ D hn (kpWhittakerLift σ D hn u) = u := by
  apply Subtype.ext
  exact projection_kpUnipotentSection σ hn _

theorem kpWhittakerLift_projection (x : kpWhittakerSubgroup σ D hn) :
    kpWhittakerLift σ D hn (kpWhittakerProjection σ D hn x) = x := by
  obtain ⟨u, hu⟩ : ∃ u, kpUnipotentSection σ hn u = x.val := x.property
  apply Subtype.ext
  change kpUnipotentSection σ hn _ = x.val
  rw [← hu]
  congr 1
  apply Subtype.ext
  change projection σ x.val = u.val
  rw [← hu, projection_kpUnipotentSection]

theorem continuous_kpWhittakerProjection :
    letI : TopologicalSpace σ.Extension := D.topology
    Continuous (kpWhittakerProjection σ D hn) := by
  let : TopologicalSpace σ.Extension := D.topology
  exact (D.continuous_projection.comp continuous_subtype_val).subtype_mk _

theorem continuous_kpWhittakerLift :
    letI : TopologicalSpace σ.Extension := D.topology
    Continuous (kpWhittakerLift σ D hn) := by
  let : TopologicalSpace σ.Extension := D.topology
  exact ((continuous_blockUnipotentSplitting n hn D (projection_surjective σ)
    σ.ker_projection_le_center (σ.ker_projection_pow n (fun a => Subtype.ext a.property))
    (BlockShape.singletons (r + 1))).comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

/-- Every compact subset of the lifted upper unipotent group lies in a compact open subgroup:
the projection identifies it homeomorphically with the upper unipotent group. -/
theorem kpWhittakerSubgroup_compactContainment :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ C : Set (kpWhittakerSubgroup σ D hn), IsCompact C →
      ∃ K : OpenSubgroup (kpWhittakerSubgroup σ D hn),
        IsCompact (K : Set (kpWhittakerSubgroup σ D hn)) ∧ C ⊆ K := by
  let : TopologicalSpace σ.Extension := D.topology
  intro C hC
  have hρ := continuous_kpWhittakerProjection σ D hn
  obtain ⟨K, hK, hCK⟩ := AllField.GeneralLinear.upperUnipotentCompactContainment F
    (LocalFieldData.ofInstances F) (r + 1) _ (hC.image hρ)
  refine ⟨K.comap (kpWhittakerProjection σ D hn) hρ, ?_, fun x hx => hCK ⟨x, hx, rfl⟩⟩
  have h : ((K.comap (kpWhittakerProjection σ D hn) hρ :
      OpenSubgroup (kpWhittakerSubgroup σ D hn)) : Set (kpWhittakerSubgroup σ D hn)) =
        kpWhittakerLift σ D hn '' (K : Set (upperUnipotent (r + 1) F)) := by
    ext x
    constructor
    · intro hx
      exact ⟨_, hx, kpWhittakerLift_projection σ D hn x⟩
    · rintro ⟨u, hu, rfl⟩
      change kpWhittakerProjection σ D hn (kpWhittakerLift σ D hn u) ∈ K
      rwa [kpWhittakerProjection_lift]
  rw [h]
  exact hK.image (continuous_kpWhittakerLift σ D hn)

/-- Every compact subset of the lifted upper unipotent group lies in a single compact subgroup. -/
theorem kpWhittakerSubgroup_isLimitOfCompactSubgroups :
    letI : TopologicalSpace σ.Extension := D.topology
    Jacquet.Localization.IsLimitOfCompactSubgroups
      (⊤ : Subgroup (kpWhittakerSubgroup σ D hn)) := by
  let : TopologicalSpace σ.Extension := D.topology
  intro C hC
  obtain ⟨K, hK, hCK⟩ := kpWhittakerSubgroup_compactContainment σ D hn
    (Subtype.val '' C) (hC.image continuous_subtype_val)
  refine ⟨K.toSubgroup.comap (⊤ : Subgroup (kpWhittakerSubgroup σ D hn)).subtype, ?_,
    fun x hx => hCK ⟨x, hx, rfl⟩⟩
  exact (isClosed_univ.isClosedEmbedding_subtypeVal).isCompact_preimage hK

/-- Compact open subgroups form a basis of identity neighbourhoods of the lifted upper
unipotent group. -/
theorem kpWhittakerSubgroup_compactOpenBasis :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ O : Set (kpWhittakerSubgroup σ D hn), IsOpen O → (1 : kpWhittakerSubgroup σ D hn) ∈ O →
      ∃ K : OpenSubgroup (kpWhittakerSubgroup σ D hn),
        IsCompact (K : Set (kpWhittakerSubgroup σ D hn)) ∧
          (K : Set (kpWhittakerSubgroup σ D hn)) ⊆ O := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : LocallyCompactSpace (kpWhittakerSubgroup σ D hn) :=
    (kpParabolicTriple σ D hn (BlockShape.singletons (r + 1))).closed_U.locallyCompactSpace
  intro O hO h1
  exact compactOpenSubgroupBasis _ O (hO.mem_nhds h1)

/-- Every element of the lifted upper unipotent group lies in a compact open subgroup. -/
theorem kpWhittakerSubgroup_compactOpenCover :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ g : kpWhittakerSubgroup σ D hn, ∃ K : OpenSubgroup (kpWhittakerSubgroup σ D hn),
      IsCompact (K : Set (kpWhittakerSubgroup σ D hn)) ∧ g ∈ K := by
  let : TopologicalSpace σ.Extension := D.topology
  intro g
  obtain ⟨K, hK, hgK⟩ := kpWhittakerSubgroup_compactContainment σ D hn {g} isCompact_singleton
  exact ⟨K, hK, hgK rfl⟩

theorem kpWhittakerCharacter_eq_comp (ψ : UnitaryAdditiveCharacter F) :
    kpWhittakerCharacter σ D hn ψ =
      (Whittaker.standardCharacter ψ r).comp (kpWhittakerProjection σ D hn) :=
  rfl

/-- The Whittaker character of the lifted group is continuous. -/
theorem continuous_kpWhittakerCharacter (ψ : UnitaryAdditiveCharacter F) :
    letI : TopologicalSpace σ.Extension := D.topology
    Continuous (kpWhittakerCharacter σ D hn ψ) := by
  let : TopologicalSpace σ.Extension := D.topology
  exact (Whittaker.standardCharacterContinuous ψ r).continuous.comp
    (continuous_kpWhittakerProjection σ D hn)

/-- The Whittaker character of the lifted group has open kernel. -/
theorem isOpen_ker_kpWhittakerCharacter (ψ : UnitaryAdditiveCharacter F) :
    letI : TopologicalSpace σ.Extension := D.topology
    IsOpen ((kpWhittakerCharacter σ D hn ψ).ker : Set (kpWhittakerSubgroup σ D hn)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  exact isOpen_ker_of_continuous_complex_character _ (continuous_kpWhittakerCharacter σ D hn ψ)

/-- For a non-open cell with lifted permutation matrix `w'`, there is a lifted upper
unipotent element `x` with `w'⁻¹ * x * w'` still in the lifted upper unipotent group
and with Whittaker character value different from `1`. Take the `n`-th power of the
lift of the linear witness for `t ↦ ψ(n t)`. The projection kernel is central and killed
by `n`, so the conjugated lift and the lift of the conjugate have equal `n`-th powers. -/
theorem kpNonOpenWitness (ψ : UnitaryAdditiveCharacter F)
    (v : Geometric.MinimalRepresentatives (BlockShape.singletons (r + 1))
      (BlockShape.singletons (r + 1)))
    (hv : v.val ≠ (BlockShape.singletons (r + 1)).reversePermutation.symm) :
    ∃ x : kpWhittakerSubgroup σ D hn,
      (sectionMap σ (permutation (r + 1) F v.val))⁻¹ * x.val *
          sectionMap σ (permutation (r + 1) F v.val) ∈ kpWhittakerSubgroup σ D hn ∧
        kpWhittakerCharacter σ D hn ψ x ≠ 1 := by
  classical
  let B := BlockShape.singletons (r + 1)
  let w := permutation (r + 1) F v.val
  let w' := sectionMap σ w
  let ψ' : AddChar F ℂ := ψ.complex.mulShift (n : F)
  have hψ' : ψ' ≠ 1 := by
    obtain ⟨t, ht⟩ := AddChar.ne_one_iff.mp ψ.nontrivial
    refine AddChar.ne_one_iff.mpr ⟨(n : F)⁻¹ * t, ?_⟩
    change ψ.complex ((n : F) * ((n : F)⁻¹ * t)) ≠ 1
    rw [mul_inv_cancel_left₀ hn, HarmonicAnalysis.UnitaryAdditiveCharacter.complex_apply]
    intro h
    exact ht (Subtype.ext h)
  obtain ⟨q₀, hq₀, hθ⟩ := Whittaker.nonOpenCharacterWitness F r B ψ' hψ' v hv
  let g : GeneralLinear (r + 1) F := q₀.val.val
  have hgU : g ∈ B.unipotentSubgroup F := by
    rw [BlockShape.singletons_unipotentSubgroup]
    exact q₀.val.property
  have hcU : w⁻¹ * g * w ∈ B.unipotentSubgroup F := by
    rw [← Geometric.stabilizerToInducing_apply (B.parabolic F) (upperUnipotent (r + 1) F) w q₀]
    exact ⟨_, hq₀, rfl⟩
  let y : kpWhittakerSubgroup σ D hn := ⟨kpUnipotentSection σ hn ⟨g, hgU⟩,
    kpUnipotentSection_mem σ D hn _⟩
  refine ⟨y ^ n, ?_, ?_⟩
  · have hq : projection σ (w'⁻¹ * kpUnipotentSection σ hn ⟨g, hgU⟩ * w') =
        projection σ (kpUnipotentSection σ hn ⟨_, hcU⟩) := by
      rw [map_mul, map_mul, map_inv, projection_kpUnipotentSection,
        projection_kpUnipotentSection, projection_sectionMap]
    have hpow := pow_eq_of_map_eq_of_central_kernel n (projection σ) σ.ker_projection_le_center
      (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) hq
    have hconj := conj_pow (i := n) (a := w'⁻¹) (b := kpUnipotentSection σ hn ⟨g, hgU⟩)
    rw [inv_inv] at hconj
    have heq : w'⁻¹ * (y ^ n).val * w' = kpUnipotentSection σ hn (⟨_, hcU⟩ ^ n) := by
      rw [Subgroup.coe_pow, map_pow, ← hpow, hconj]
    change w'⁻¹ * (y ^ n).val * w' ∈ kpWhittakerSubgroup σ D hn
    rw [heq]
    exact kpUnipotentSection_mem σ D hn _
  · intro h1
    apply hθ
    apply Units.ext
    have h2 : (kpWhittakerCharacter σ D hn ψ y : ℂ) ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, h1, Units.val_one]
    rw [kpWhittakerCharacter_apply] at h2
    rw [Whittaker.entrywiseCharacter_apply_sum, Units.val_one]
    change ψ.complex.mulShift (n : F) _ = 1
    rw [AddChar.mulShift_spec']
    convert h2 using 3
    change _ = ∑ i : Fin r, (projection σ (kpUnipotentSection σ hn ⟨g, hgU⟩)).val i.castSucc i.succ
    rw [projection_kpUnipotentSection]

/-- The stabilizer of the open cell in the lifted upper unipotent group is trivial: its
projection lies in the linear open-cell stabilizer, which is a product of upper unipotent
groups of size one, and the projection is injective on the lifted group. -/
theorem kpOpenStabilizer_eq_one
    (x : Geometric.orbitStabilizer (kpBorel σ) (kpWhittakerSubgroup σ D hn)
      (sectionMap σ (permutation (r + 1) F
        (BlockShape.singletons (r + 1)).reversePermutation.symm))) :
    x = 1 := by
  let B := BlockShape.singletons (r + 1)
  let w' := sectionMap σ (permutation (r + 1) F B.reversePermutation.symm)
  have hw : projection σ w' = (B.reverseMatrix F)⁻¹ := by
    rw [projection_sectionMap, BlockShape.reverseMatrix, GeneralLinear.permutation_inv]
    rfl
  have hU : projection σ x.val.val ∈ upperUnipotent (r + 1) F :=
    kpParabolicRadical_projection_mem_upperUnipotent σ D hn _ x.val.property
  have hP : MulAut.conj ((B.reverseMatrix F)⁻¹)⁻¹ (projection σ x.val.val) ∈ B.parabolic F := by
    have h := x.property
    change projection σ (w'⁻¹ * x.val.val * w'⁻¹⁻¹) ∈ B.parabolic F at h
    change (B.reverseMatrix F)⁻¹⁻¹ * projection σ x.val.val * (B.reverseMatrix F)⁻¹⁻¹⁻¹ ∈
      B.parabolic F
    rw [map_mul, map_mul, map_inv, map_inv, hw] at h
    exact h
  let o : Whittaker.openStabilizer B F := ⟨⟨projection σ x.val.val, hU⟩, hP⟩
  have hsub : Subsingleton (∀ i, upperUnipotent (B.size i) F) := by
    refine ⟨fun a b => funext fun i => ?_⟩
    apply Subtype.ext
    apply Units.ext
    ext j k
    have hjk : j = k := Subsingleton.elim _ _
    subst hjk
    exact (GeneralLinear.UpperUnipotent.entry_diag (a i) j).trans
      (GeneralLinear.UpperUnipotent.entry_diag (b i) j).symm
  have ho : o = 1 := (Whittaker.openStabilizerEquiv B F).injective (Subsingleton.elim _ _)
  have hq : projection σ x.val.val = 1 := congrArg (fun z : Whittaker.openStabilizer B F =>
    (z.val.val : GeneralLinear (r + 1) F)) ho
  obtain ⟨u, hu⟩ : ∃ u, kpUnipotentSection σ hn u = x.val.val := x.val.property
  have hu1 : u = 1 := by
    apply Subtype.ext
    rw [← projection_kpUnipotentSection σ hn u]
    change projection σ (kpUnipotentSection σ hn u) = 1
    rw [hu]
    exact hq
  apply Subtype.ext
  apply Subtype.ext
  change x.val.val = 1
  rw [← hu, hu1, map_one]

end Geometry

end Langlands.KazhdanPatterson
