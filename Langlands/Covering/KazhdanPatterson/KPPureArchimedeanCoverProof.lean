import Langlands.Covering.KazhdanPatterson.KPPureArchimedeanCoverStatement
import Langlands.Global.ArchimedeanRealReductive
import Langlands.Global.AdelicSmoothReproducingKernel
import Langlands.Representation.Archimedean.CoverLieGroup
import Langlands.Representation.RealReductive.MinimalParabolicPairExistence
import Langlands.Group.GL.LeviCentralQuotientMeasure
import Langlands.Analysis.Local.ModularCharacterTriviality

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory MeasureTheory.Measure Langlands.Global Langlands.RealReductive
open NormalizedTwoCocycle.Extension (projection inl)
open scoped _root_.Topology ENNReal

attribute [local instance] trivialCoefficientAction

section Projection

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type} [CommGroup A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "p" => kpNumberFieldAdelicProjection D
local notation "q" => kpPureArchimedeanProjection D
local notation "G" => kpPureArchimedeanSubgroup D

/-- The restricted projection still determines the whole linear image. -/
theorem ofInfinite_kpPureArchimedeanProjection (x : G) :
    AdelicGL.ofInfinite K r (q x) = p x.val := by
  have hx : AdelicGL.finite K r (p x.val) = 1 := x.property
  change AdelicGL.pair K r (AdelicGL.infinite K r (p x.val)) 1 = _
  rw [← hx, AdelicGL.pair_projections]

private theorem lift_mem_iff (x : D.cocycle.Extension) (y : InfiniteAdelicGL K r)
    (h : p x = AdelicGL.ofInfinite K r y) : ∃ hx : x ∈ G, q ⟨x, hx⟩ = y := by
  have hx : AdelicGL.finite K r (p x) = 1 := by
    rw [h]; exact AdelicGL.finite_pair K r y 1
  refine ⟨hx, ?_⟩
  change AdelicGL.infinite K r (p x) = y
  rw [h]; exact AdelicGL.infinite_pair K r y 1

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

include hOpen hπ in
/-- Restricting the adelic projection over the infinite factor preserves the
finite central covering property. -/
theorem isFiniteCentralCover_kpPureArchimedeanProjection [Finite A] :
    letI := D.adelicTopology
    IsFiniteCentralCover q := by
  let := D.adelicTopology
  have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  have hker (x : G) (hx : x ∈ (q).ker) : x.val = inl D.cocycle x.val.left := by
    apply (kpNumberFieldAdelicProjection_eq_one_iff D _).mp
    rw [← ofInfinite_kpPureArchimedeanProjection D x, MonoidHom.mem_ker.mp hx, map_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := kpNumberFieldAdelicProjection_surjective D (AdelicGL.ofInfinite K r y)
    obtain ⟨h, he⟩ := lift_mem_iff D x y hx
    exact ⟨⟨x, h⟩, he⟩
  · have hc : Continuous q :=
      (AdelicGL.infinite K r).continuous.comp (hp.continuous.comp continuous_subtype_val)
    have ho : IsOpenMap q := by
      intro U hU
      obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
      have he : q '' (Subtype.val ⁻¹' V : Set G) = AdelicGL.ofInfinite K r ⁻¹' (p '' V) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x.val, hx, (ofInfinite_kpPureArchimedeanProjection D x).symm⟩
        · rintro ⟨x, hx, h⟩
          obtain ⟨hm, he⟩ := lift_mem_iff D x y h
          exact ⟨⟨x, hm⟩, hx, he⟩
      rw [he]
      exact (hp.isOpenMap V hV).preimage (AdelicGL.ofInfinite K r).continuous
    apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
    intro x
    obtain ⟨U, hu, hx, hi⟩ := hp.isLocallyInjective x.val
    have hv : IsOpen (Subtype.val ⁻¹' U : Set G) := hu.preimage continuous_subtype_val
    refine ⟨_, hv.mem_nhds hx, _root_.Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hc.comp continuous_subtype_val) ?_ (ho.comp hv.isOpenMap_subtype_val)⟩
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    apply hi a.property b.property
    rw [← ofInfinite_kpPureArchimedeanProjection D a.val,
      ← ofInfinite_kpPureArchimedeanProjection D b.val]
    exact congrArg (AdelicGL.ofInfinite K r) hab
  · apply Set.Finite.of_finite_image _ Subtype.val_injective.injOn
    apply (Set.finite_range (inl D.cocycle)).subset
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.val.left, (hker x hx).symm⟩
  · intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply Subtype.ext
    change y.val * x.val = x.val * y.val
    rw [hker x hx]
    exact Subgroup.mem_center_iff.mp (D.cocycle.inl_mem_center x.val.left) y.val

end Projection

private theorem modular_projection {E B : Type} [Group E] [Group B]
    [TopologicalSpace E] [TopologicalSpace B] [IsTopologicalGroup E] [IsTopologicalGroup B]
    [LocallyCompactSpace E] [LocallyCompactSpace B] [SecondCountableTopology E]
    [SecondCountableTopology B] (q : E →* B) (hq : IsFiniteCentralCover q) (x : E) :
    modularCharacter (q x) = modularCharacter x := by
  borelize E B
  let μ : Measure E := haar
  let ν := μ.map q
  have hc := hq.isLocalHomeomorph.continuous
  have : ν.IsHaarMeasure := isHaarMeasure_map μ q hc hq.surjective
    (hasBasis_cocompact.tendsto_right_iff.mpr fun _ h =>
      (hq.isProperMap.isCompact_preimage h).compl_mem_cocompact)
  have he : Measure.map (· * q x) ν = Measure.map q (Measure.map (· * x) μ) := by
    rw [Measure.map_map (measurable_mul_const (q x)) hc.measurable,
      Measure.map_map hc.measurable (measurable_mul_const x)]
    congr 1
    funext y
    exact (map_mul q y x).symm
  rw [Langlands.ModularCharacter.map_mul_right_eq_smul μ, Measure.map_smul _ hc.measurable.aemeasurable,
    Langlands.ModularCharacter.map_mul_right_eq_smul ν] at he
  let C : TopologicalSpace.PositiveCompacts B := Classical.arbitrary _
  have h := congrArg (fun m : Measure B => m (C : Set B)) he
  change modularCharacter (q x) • ν C = modularCharacter x • ν C at h
  exact ENNReal.coe_inj.mp ((ENNReal.mul_left_inj
    (measure_pos_of_nonempty_interior ν C.interior_nonempty).ne' C.isCompact.measure_lt_top.ne).mp h)

open Langlands.Automorphic.GroupSchemeFunctions _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj in

private theorem infinite_modular (K : Type) [Field K] [NumberField K] (r : ℕ)
    [LocallyCompactSpace (InfiniteAdelicGL K r)] (x : InfiniteAdelicGL K r) :
    modularCharacter x = 1 := by
  let G := GroupScheme.GeneralLinear.groupScheme (Fin r) (CommRingCat.of K)
  have : IsAffine G.X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin r) (CommRingCat.of K)
  have hG := GroupScheme.isConnectedReductive_generalLinear K (Fin r)
  have : LocallyOfFiniteType G.X.hom := by have := hG.smooth; infer_instance
  let e := (GeneralLinearGroupPoints.infiniteHomeomorph K r).symm
  rw [← Langlands.Aubert.General.modularCharacter_continuousMulEquiv e]
  let ν : Measure (InfiniteAdelicGroupPoints K G) := haar
  have : ν.IsMulRightInvariant := infiniteHaar_isMulRightInvariant K G hG
  change modularCharacterFun (e x) = 1
  rw [modularCharacterFun_eq_haarScalarFactor ν]
  simp only [map_mul_right_eq_self, haarScalarFactor_self]

/-- Geometry and Haar invariance of the whole infinite subgroup. -/
theorem kpPureArchimedeanCover : KPPureArchimedeanCoverStatement := by
  intro K _ _ n r _ A _ _ D _ _ hOpen hπ
  let := D.adelicTopology
  have : IsTopologicalGroup D.cocycle.Extension := D.adelic_isTopologicalGroup hOpen
  let R := infiniteAdelicGLRealReductive K r
  let q := kpPureArchimedeanProjection D
  have hq : IsFiniteCentralCover q := isFiniteCentralCover_kpPureArchimedeanProjection D hOpen hπ
  have : LocallyCompactSpace (InfiniteAdelicGL K r) := R.locallyCompactSpace
  have : SecondCountableTopology (InfiniteAdelicGL K r) := R.secondCountableTopology
  have : T2Space (kpPureArchimedeanSubgroup D) := hq.t2Space
  have : LocallyCompactSpace (kpPureArchimedeanSubgroup D) := hq.locallyCompactSpace
  have : SecondCountableTopology (kpPureArchimedeanSubgroup D) := hq.secondCountableTopology
  obtain ⟨P, hP⟩ := exists_minimalParabolicPair R
  refine ⟨hq, inferInstance, inferInstance,
    R.finite_connectedComponents_cover q hq P (P.isMinimal_iff_isMinimalParabolicPair.mp hP), ?_⟩
  intro _ _ μ _
  have : μ.IsMulRightInvariant := Langlands.Haar.isMulRightInvariant_of_modularCharacter_eq_one
    (fun x => (modular_projection q hq x).symm.trans (infinite_modular K r (q x))) μ
  exact Langlands.isInvInvariant_of_isMulRightInvariant μ

end Langlands.KazhdanPatterson
