import Langlands.Covering.KazhdanPatterson.KPFiniteCellProjection

/-! # Fixed levels for simultaneous cell projections -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands BaseChange BaseChange.WeylJacquet
open NormalizedTwoCocycle.Extension (projection inl)
open KTheory CharZeroLocalField Unramified Correspondence Hecke.TestFunction
open HarmonicAnalysis HarmonicAnalysis.Distribution _root_.MeasureTheory
open scoped Classical
attribute [local instance] trivialCoefficientAction heckeFieldTopology heckeFieldValuativeRel
  heckeFieldLocalField heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

private theorem distribution_eq_zero_of_fixed_subsingleton
    {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] [AddCommGroup V] [Module ℂ V]
    (μ : Measure G) [μ.IsHaarMeasure] (π : Representation ℂ G V) (hπ : IsAdmissible π)
    {K : OpenSubgroup G} {f : SchwartzBruhat G}
    (hf : f ∈ biInvariant K.toSubgroup K.toSubgroup)
    (h : ¬ Nontrivial (fixedVectors π K.toSubgroup)) : Character.distribution μ π hπ f = 0 := by
  let := hπ.2 K
  have : Subsingleton (fixedVectors π K.toSubgroup) := not_nontrivial_iff_subsingleton.mp h
  rw [Character.distribution_eq_fixedVectors μ π hπ K hf]
  exact (congrArg (LinearMap.trace ℂ (fixedVectors π K.toSubgroup))
    (Subsingleton.elim _ 0)).trans (map_zero _)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ}
local notation "G" => GeneralLinear (r+1) F
local notation "I" => (singletons (r+1)).leviCongruenceOpenSubgroup F

section
variable (σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F)) (D : LocalSplitData (projection σ))
  [Fintype (rootsOfUnity n F)] (ε : rootsOfUnity n F →* ℂˣ)
  (ϖ : Fˣ) (a : StrictWeight (r+1) →₀ ℂ)

theorem kpInterpolatedCellTest_mem :
    kpInterpolatedCellTest ϖ a ∈ biInvariant (I).toSubgroup (I).toSubgroup := by
  apply Submodule.sum_mem
  intro w _
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (doubleCosetIndicator_mem _ _ _))

private theorem projection_mem {K : Subgroup σ.Extension} :
    letI := D.topology
    letI := D.isTopologicalGroup
    ∀ {f : SchwartzBruhat σ.Extension}, f ∈ biInvariant K K →
      antiGenuineProjection (inl σ) ε f ∈ biInvariant K K := by
  let := D.topology
  let := D.isTopologicalGroup
  intro f hf
  constructor
  · intro k x
    rw [antiGenuineProjection_apply, antiGenuineProjection_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    have hc : (k : σ.Extension) * inl σ z = inl σ z * k :=
      Subgroup.mem_center_iff.mp (σ.ker_projection_le_center (by
        rw [MonoidHom.mem_ker, NormalizedTwoCocycle.Extension.projection_inl])) k
    rw [← mul_assoc, ← hc, mul_assoc, hf.1 k]
  · intro k x
    rw [antiGenuineProjection_apply, antiGenuineProjection_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    rw [← mul_assoc, hf.2 k]

theorem kpInterpolatedCoverTest_mem :
    letI := D.topology
    kpInterpolatedCoverTest σ D ε ϖ a ∈ biInvariant (D.liftSubgroup I) (D.liftSubgroup I) := by
  let := D.topology
  let := D.isTopologicalGroup
  let := D.t2Space
  apply Submodule.sum_mem
  intro w _
  apply Submodule.smul_mem
  unfold kpProjectedRegularCellTest
  apply Submodule.smul_mem
  apply projection_mem σ D ε
  unfold kpCoveredRegularCellTest
  apply Submodule.smul_mem
  exact doubleCosetIndicator_mem (D.liftOpenSubgroup I) _ _
end

variable {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p)
  (e : E.Carrier ≃+* F) (he : Continuous e) (he' : Continuous e.symm)
  [Fintype (rootsOfUnity n F)] (hn : (n : F) ≠ 0)
  (κ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
local notation "σ" => κ.pointwiseMul (determinantTwist H c)
variable (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist (r := r+1) H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (z : Fin (r+1) → ℂˣ) (ϖ : Fˣ)

/-- Projection on arbitrary competitor sets having only finitely many members with
nontrivial fixed space at the corresponding cell level. -/
def KPCellProjectionAtLevel : Prop :=
  letI := D.topology
  ∀ (S : Set (AutomorphicObject.{0,0} E r.succPNat)) (T : Set (KPCellCompetitor σ D ε)),
    {A ∈ S | Nontrivial (fixedVectors (kpCellOrdinaryModel E A e he he') (I).toSubgroup)}.Finite →
    {X ∈ T | Nontrivial (fixedVectors X.val.obj.representation (D.liftSubgroup I))}.Finite →
    ∃ a : StrictWeight (r+1) →₀ ℂ, IsKPFiniteCellProjection E e he he' hn κ H c D ε z S T
      (kpInterpolatedCellTest ϖ a) (kpInterpolatedCoverTest σ D ε.val ϖ a)

set_option maxHeartbeats 1000000 in
theorem kpCellProjectionAtLevel_of_finite
    (h : letI := D.topology
      ∀ (S : Set (AutomorphicObject.{0,0} E r.succPNat)) (T : Set (KPCellCompetitor σ D ε)),
        S.Finite → T.Finite → ∃ a : StrictWeight (r+1) →₀ ℂ,
        IsKPFiniteCellProjection E e he he' hn κ H c D ε z S T
          (kpInterpolatedCellTest ϖ a) (kpInterpolatedCoverTest σ D ε.val ϖ a)) :
    KPCellProjectionAtLevel E e he he' hn κ H c D ε z ϖ := by
  let := D.topology
  let := D.isTopologicalGroup
  let := D.t2Space
  let := D.locallyCompactSpace
  let := D.totallyDisconnectedSpace
  intro S T hS hT
  obtain ⟨a, ha, hm, ho, hg⟩ := h _ _ hS hT
  refine ⟨a, ha, hm, ?_, ?_⟩
  · intro _ _ μ _ A hA
    by_cases hI : Nontrivial (fixedVectors (kpCellOrdinaryModel E A e he he') (I).toSubgroup)
    · exact ho μ A ⟨hA, hI⟩
    obtain ⟨b, _, _, hb, _⟩ := h {A} ∅ (Set.finite_singleton _) Set.finite_empty
    refine Eq.trans ?_ (hb μ A (Set.mem_singleton A))
    exact (distribution_eq_zero_of_fixed_subsingleton μ _ _ (kpInterpolatedCellTest_mem ϖ a) hI).trans
      (distribution_eq_zero_of_fixed_subsingleton μ _ _ (kpInterpolatedCellTest_mem ϖ b) hI).symm
  · intro _ _ ν _ X hX
    by_cases hI : Nontrivial (fixedVectors X.val.obj.representation (D.liftSubgroup I))
    · exact hg ν X ⟨hX, hI⟩
    obtain ⟨b, _, _, _, hb⟩ := h ∅ {X} Set.finite_empty (Set.finite_singleton _)
    refine Eq.trans ?_ (hb ν X (Set.mem_singleton X))
    exact (distribution_eq_zero_of_fixed_subsingleton ν _ _ (K := D.liftOpenSubgroup I)
      (kpInterpolatedCoverTest_mem σ D ε.val ϖ a) hI).trans
      (distribution_eq_zero_of_fixed_subsingleton ν _ _ (K := D.liftOpenSubgroup I)
        (kpInterpolatedCoverTest_mem σ D ε.val ϖ b) hI).symm

end Langlands.KazhdanPatterson
