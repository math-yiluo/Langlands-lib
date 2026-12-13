import Langlands.Covering.KazhdanPatterson.KPCoverDescendedFourierVanishing
import Langlands.BaseChange.SubgroupCharacter.SubgroupDescendedDensityFromFourier

/-! # Exponential coordinates on a cover descent slice -/

noncomputable section

namespace Langlands.KazhdanPatterson

universe u v uW

open BaseChange MeasureTheory Measure HarmonicAnalysis UnitConjugation Character Set Function
  Metric _root_.Topology
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {F : Type u} {C₀ : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CommGroup C₀] [CharZero F]

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : CompleteSpace F := LocalGalois.localNormedField_complete F
private local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
private local instance : ProperSpace F :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F

variable {A : Type v} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
  {κ : CentralTwoCocycle Aˣ C₀} {D : LocalSplitData (projection κ)} {s : κ.Extension}
  (B₀ : CoverSemisimpleSlice (F := F) κ D s)

local notation "α" => unitConjugationAlgEquiv (F := F) (projection κ s)
local notation "S" => adjointFixedAlgebra α
local notation "G" => κ.Extension

namespace CoverSemisimpleSlice

variable [IsUltrametricDist A]
private local instance : IsUltrametricDist S := IsUltrametricDist.subtype (fun x : A => x ∈ S)
private local instance : ProperSpace S := FiniteDimensional.proper F S

/-- A single invariant distribution agrees in small exponential charts with
both the slice distribution and its extension near zero. -/
def HasExponentialCutoff (Γ : Subgroup Sˣ) (C : Set S)
    (T₀ : Distribution S) (T : Distribution B₀.domain) : Prop :=
  IsClopen C → (0 : S) ∈ C → IsSubgroupConjugationInvariant Γ T₀ →
  (∀ f : SchwartzBruhat B₀.domain, support (f : B₀.domain → ℂ) ⊆ Subtype.val ⁻¹' C →
    T₀ (SchwartzBruhat.extendZero (B₀.isOpen_domain) f) = T f) →
  InvariantExponentialDomainStatement S →
  ∃ D : Distribution S, IsSubgroupConjugationInvariant Γ D ∧
    B₀.HasExponentialTestAgreement D T ∧
    ∃ δ > (0 : ℝ), ∀ (t : ℝ) (ht : 0 < t) (ht₁ : t < 1), t ≤ δ →
      ∀ (htU : closedBall (0 : S) t ⊆ B₀.domain),
        ∀ E : closedBall (0 : S) t ≃ₜ normUnitCongruence (R := S) ht.le ht₁,
          (∀ x, ((E x).val : S) = NormedSpace.exp (x : S)) →
          ExponentialTraceChartAgreement (IsUltrametricDist.isOpen_closedBall (0 : S) ht.ne') E
            ((B₀.isOpen_domain).isOpenEmbedding_subtypeVal.comp
              (B₀.isOpenEmbedding_normSlice ht ht₁ htU)) D T₀

set_option maxHeartbeats 1600000 in
/-- The exponential cutoff of `T₀` is the required `Γ`-invariant distribution. -/
theorem exponentialCutoff (Γ : Subgroup Sˣ) (C : Set S)
    (T₀ : Distribution S) (T : Distribution B₀.domain) :
    B₀.HasExponentialCutoff Γ C T₀ T := by
  intro hC h₀ hInv hAgree hDomain
  obtain ⟨Ω, hΩ, hΩ₀, hΩinv, he⟩ := hDomain
  let D := exponentialCutoffDistribution hΩ.1 he T₀
  let hU := B₀.isOpen_domain
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp ((hC.2.inter hΩ.2).mem_nhds ⟨h₀, hΩ₀⟩)
  have hδ (t : ℝ) (ht : t ≤ r / 2) : closedBall (0 : S) t ⊆ C ∩ Ω :=
    (closedBall_subset_ball (ht.trans_lt (half_lt_self hr))).trans hrB
  have hBoth (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (htδ : t ≤ r / 2)
      (htU : closedBall (0 : S) t ⊆ B₀.domain)
      (E : closedBall (0 : S) t ≃ₜ normUnitCongruence (R := S) ht.le ht₁)
      (hE : ∀ x, ((E x).val : S) = NormedSpace.exp (x : S)) :
      ExponentialTraceChartAgreement (IsUltrametricDist.isOpen_closedBall (0 : S) ht.ne') E
        (B₀.isOpenEmbedding_normSlice ht ht₁ htU) D T ∧
      ExponentialTraceChartAgreement (IsUltrametricDist.isOpen_closedBall (0 : S) ht.ne') E
        (hU.isOpenEmbedding_subtypeVal.comp
          (B₀.isOpenEmbedding_normSlice ht ht₁ htU)) D T₀ := by
    let M := normUnitCongruence (R := S) ht.le ht₁
    let b := B₀.normSlice ht ht₁ htU
    let hb := B₀.isOpenEmbedding_normSlice ht ht₁ htU
    have hJ : IsOpenEmbedding ((Subtype.val : B₀.domain → S) ∘ b) := hU.isOpenEmbedding_subtypeVal.comp hb
    have hI : IsOpenEmbedding ((Subtype.val : closedBall (0 : S) t → S) ∘ E.symm) :=
      (IsUltrametricDist.isOpen_closedBall (0 : S) ht.ne').isOpenEmbedding_subtypeVal.comp
        E.symm.isOpenEmbedding
    have hΩMem (k : M) : (E.symm k).val ∈ Ω := (hδ t htδ (E.symm k).property).2
    have hChart (k : M) : NormedSpace.exp ((E.symm k).val : S) - 1 = (b k).val := by
      have h := hE (E.symm k)
      rw [E.apply_symm_apply] at h
      exact congrArg (fun y : S => y - 1) h.symm
    have hValue (g : SchwartzBruhat M) : D (openEmbeddingTestExtension hI g) =
        T₀ (openEmbeddingTestExtension hJ g) :=
      exponentialCutoffDistribution_chart hΩ.1 he T₀ hI hJ hΩMem hChart g
    refine ⟨fun g => (hValue g).trans ?_, hValue⟩
    have hSupport : support (openEmbeddingTestExtension hb g : B₀.domain → ℂ) ⊆
        Subtype.val ⁻¹' C := by
      intro y hy
      have hR : y ∈ range b := by
        by_contra hn
        exact hy (openEmbeddingTestExtension_apply_of_not_mem hb g hn)
      obtain ⟨k, rfl⟩ := hR
      have hk : (b k).val ∈ closedBall (0 : S) t := by
        rw [mem_closedBall, dist_zero_right]
        exact k.property
      exact (hδ t htδ hk).1
    have hTest : openEmbeddingTestExtension hJ g =
        SchwartzBruhat.extendZero hU (openEmbeddingTestExtension hb g) := by
      apply Hecke.TestFunction.ext
      intro y
      by_cases hy : y ∈ range ((Subtype.val : B₀.domain → S) ∘ b)
      · obtain ⟨k, rfl⟩ := hy
        exact (openEmbeddingTestExtension_apply hJ g k).trans (by
          rw [show ((Subtype.val : B₀.domain → S) ∘ b) k = (b k).val from rfl,
            SchwartzBruhat.extendZero_apply_subtype, openEmbeddingTestExtension_apply])
      · rw [openEmbeddingTestExtension_apply_of_not_mem hJ g hy]
        by_cases hyU : y ∈ B₀.domain
        · rw [SchwartzBruhat.extendZero_apply_of_mem hU _ hyU]
          symm
          exact openEmbeddingTestExtension_apply_of_not_mem hb g fun ⟨k, hk⟩ =>
            hy ⟨k, congrArg Subtype.val hk⟩
        · exact (SchwartzBruhat.extendZero_apply_of_not_mem hU _ hyU).symm
    rw [hTest, hAgree _ hSupport]
  refine ⟨D, exponentialCutoffDistribution_subgroupInvariant (F := F) hΩ.1 _ he T₀ hInv
      (fun u _ x => hΩinv u x),
    ⟨r / 2, half_pos hr, fun t ht ht₁ htδ htU E hE =>
      (hBoth t ht ht₁ htδ htU E hE).1⟩,
    r / 2, half_pos hr, fun t ht ht₁ htδ htU E hE => (hBoth t ht ht₁ htδ htU E hE).2⟩

end CoverSemisimpleSlice
end Langlands.KazhdanPatterson
