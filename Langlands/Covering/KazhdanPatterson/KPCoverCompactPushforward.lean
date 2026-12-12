import Langlands.Covering.KazhdanPatterson.KPCoverNormTraceSmoothing
import Langlands.Covering.KazhdanPatterson.KPSemisimpleDescentCutoff

/-! # Restriction of the lifted descent to compact congruence slices -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange MeasureTheory Measure HarmonicAnalysis UnitConjugation Character Set Function
  Metric _root_.Topology
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {F A : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CommGroup A]

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : CompleteSpace F := LocalGalois.localNormedField_complete F
private local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
private local instance : ProperSpace F :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F

variable {R : Type*} [NormedRing R] [NormedAlgebra F R] [FiniteDimensional F R]
  {σ : CentralTwoCocycle Rˣ A} {D : LocalSplitData (projection σ)} {s : σ.Extension}
  (B : CoverSemisimpleSlice (F := F) σ D s)

local notation "α" => unitConjugationAlgEquiv (F := F) (projection σ s)
local notation "S" => adjointFixedAlgebra α
local notation "G" => σ.Extension

namespace CoverSemisimpleSlice

/-- The part of the semisimple slice where its lift is in the image of the splitting. -/
def splitDomain : Set S := Subtype.val '' (B.lift ⁻¹' range D.lift)

theorem isOpen_splitDomain : IsOpen B.splitDomain := by
  let := D.topology
  exact B.isOpen_domain.isOpenMap_subtype_val _
    (D.isOpenEmbedding_lift.isOpen_range.preimage B.continuous_lift)

theorem zero_mem_splitDomain : (0 : S) ∈ B.splitDomain :=
  ⟨⟨0, B.zero_mem⟩, ⟨1, D.lift.map_one.trans B.lift_zero.symm⟩, rfl⟩

theorem splitDomain_subset : B.splitDomain ⊆ B.domain := by
  rintro _ ⟨y, _, rfl⟩
  exact y.property

variable [IsUltrametricDist R]
private local instance : IsUltrametricDist S := IsUltrametricDist.subtype (fun x : R => x ∈ S)
private local instance : ProperSpace S := FiniteDimensional.proper F S

section Slice

variable {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
local notation "M" => normUnitCongruence (R := S) ht₀.le ht₁

/-- Additive coordinates of a compact fixed-unit level inside the domain. -/
def normSlice (htU : closedBall (0 : S) t ⊆ B.domain) (m : M) : B.domain :=
  ⟨normUnitCoordinate ht₀.le ht₁ m, htU (mem_closedBall_zero_iff.mpr m.property)⟩

theorem isOpenEmbedding_normSlice (htU : closedBall (0 : S) t ⊆ B.domain) :
    IsOpenEmbedding (B.normSlice ht₀ ht₁ htU) := by
  apply IsOpenEmbedding.of_comp _ B.isOpen_domain.isOpenEmbedding_subtypeVal
  change IsOpenEmbedding (normUnitCoordinate (A := S) ht₀.le ht₁)
  exact ((Homeomorph.subRight (1 : S)).isOpenEmbedding.comp Units.isOpenEmbedding_val).comp
    (isOpen_normUnitCongruence ht₀ ht₁).isOpenEmbedding_subtypeVal

variable (htK : (normUnitCongruence (R := R) ht₀.le ht₁ : Set Rˣ) ⊆ D.base)
  (htU : closedBall (0 : adjointFixedAlgebra (unitConjugationAlgEquiv (F := F) (projection σ s))) t ⊆ B.splitDomain)

/-- On the split part of the slice, the lift of `m − 1` is the split image of `m`. -/
theorem lift_normSlice (m : M) :
    B.lift (B.normSlice ht₀ ht₁ (htU.trans B.splitDomain_subset) m) =
      D.lift (subgroupNormSliceHom α D.base.toSubgroup ht₀ ht₁ htK m) := by
  let y := B.normSlice ht₀ ht₁ (htU.trans B.splitDomain_subset) m
  have hy : y.val ∈ B.splitDomain := htU (mem_closedBall_zero_iff.mpr m.property)
  obtain ⟨z, ⟨g, hg⟩, hz⟩ := hy
  have hzy : z = y := Subtype.ext hz
  subst z
  change B.lift y = _
  rw [← hg]
  apply congrArg D.lift
  apply Subtype.ext
  apply Units.ext
  rw [← D.projects g, hg, B.projects]
  change 1 + ((m.val : S).val - 1) = (m.val : S).val
  abel

end Slice

variable [SecondCountableTopology R]

/-- Restrict a factorized pushforward to a product of an open subgroup of the cover
and a compact slice level, retaining the formula for tensor tests. -/
def HasCompactPushforward [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (S)ˣ] [BorelSpace (S)ˣ]
    (ρ : Measure S) [ρ.IsAddHaarMeasure] : Prop :=
  letI := D.topology
  letI := D.isTopologicalGroup
  letI := D.t2Space
  ∀ [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μK : Measure G) [IsFiniteMeasureOnCompacts μK] [SFinite μK]
    (P : SchwartzBruhat (G × B.domain) →ₗ[ℂ] SchwartzBruhat G)
    (Δ : Distribution G) (T : Distribution B.domain),
  SchwartzBruhat.IsTestPushforward (μK.prod (ρ.comap Subtype.val)) μK B.conjugation P →
  Δ.comp P = Distribution.tensor (Distribution.ofMeasure μK) T →
  ∀ (K' : OpenSubgroup G) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (htK : (normUnitCongruence (R := R) ht₀.le ht₁ : Set Rˣ) ⊆ D.base)
    (htU : closedBall (0 : S) t ⊆ B.splitDomain),
    ∃ Q : SchwartzBruhat (K' × normUnitCongruence (R := S) ht₀.le ht₁) →ₗ[ℂ] SchwartzBruhat G,
      SchwartzBruhat.IsTestPushforward ((μK.comap (Subtype.val : K' → G)).prod
        (ρ.comap (normUnitCoordinate (A := S) ht₀.le ht₁))) μK
        (Character.compactSliceConjugation K'
          (D.lift.comp (subgroupNormSliceHom α D.base.toSubgroup ht₀ ht₁ htK)) s) Q ∧
      ∀ (f : SchwartzBruhat K') (g : SchwartzBruhat (normUnitCongruence (R := S) ht₀.le ht₁)),
        Δ (Q (SchwartzBruhat.tensor f g)) = (∫ k, f k ∂(μK.comap (Subtype.val : K' → G))) *
          T (openEmbeddingTestExtension
            (B.isOpenEmbedding_normSlice ht₀ ht₁ (htU.trans B.splitDomain_subset)) g)

theorem compactPushforward [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (S)ˣ] [BorelSpace (S)ˣ]
    (ρ : Measure S) [ρ.IsAddHaarMeasure] :
    B.HasCompactPushforward ρ := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  intro _ _ _ μK _ _ P Δ T hP hT K' t ht₀ ht₁ htK htU
  have hUK := B.isOpen_domain
  let : SecondCountableTopology S := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology B.domain := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology K' := IsEmbedding.subtypeVal.secondCountableTopology
  let M := normUnitCongruence (R := S) ht₀.le ht₁
  let b := B.normSlice ht₀ ht₁ (htU.trans B.splitDomain_subset)
  have hb : IsOpenEmbedding b := B.isOpenEmbedding_normSlice ht₀ ht₁ (htU.trans B.splitDomain_subset)
  let : SecondCountableTopology M := hb.isEmbedding.secondCountableTopology
  let : CompactSpace M := isCompact_iff_compactSpace.mp (isCompact_normUnitCongruence ht₀.le ht₁)
  let : LocallyCompactSpace B.domain := hUK.locallyCompactSpace
  have hSub := hUK.isOpenEmbedding_subtypeVal
  let ω := ρ.comap (Subtype.val : B.domain → S)
  let : IsFiniteMeasureOnCompacts ω :=
    IsFiniteMeasureOnCompacts.comap' ρ hSub.continuous hSub.measurableEmbedding
  let : IsFiniteMeasureOnCompacts (ω.comap b) :=
    IsFiniteMeasureOnCompacts.comap' ω hb.continuous hb.measurableEmbedding
  have ha : IsOpenEmbedding (Subtype.val : K' → G) := K'.isOpen.isOpenEmbedding_subtypeVal
  have hid : IsOpenEmbedding (id : G → G) := IsOpenEmbedding.id
  have hP' : SchwartzBruhat.IsTestPushforward (μK.prod ω) (μK.comap id)
      B.conjugation P := by
    have h : Measure.comap id μK = μK := Measure.comap_id μK
    rw [h]
    exact hP
  have hT' : (Δ.comp (openEmbeddingTestExtension hid)).comp P =
      Distribution.tensor (Distribution.ofMeasure μK) T := by
    rw [← hT]
    ext f
    change Δ (openEmbeddingTestExtension hid (P f)) = Δ (P f)
    rw [openEmbeddingTestExtension_id]
  obtain ⟨Q, hQ, hEval⟩ := restrictedDescentPushforward ha hb hid μK ω μK
    B.conjugation P Δ T (by rw [range_id]; exact isClosed_univ) hP' hT'
  have hbρ : ω.comap b = ρ.comap (normUnitCoordinate (A := S) ht₀.le ht₁) :=
    Measure.comap_comap (fun _ hA => hb.measurableEmbedding.measurableSet_image.mpr hA)
      Subtype.val_injective (fun _ hA => hSub.measurableEmbedding.measurableSet_image.mpr hA) ρ
  have hMap : id ∘ B.conjugation ∘ Prod.map (Subtype.val : K' → G) b =
      Character.compactSliceConjugation K'
        (D.lift.comp (subgroupNormSliceHom α D.base.toSubgroup ht₀ ht₁ htK)) s := by
    funext z
    change z.1.val * (s * B.lift (b z.2)) * z.1.val⁻¹ = _
    dsimp only [b]
    rw [B.lift_normSlice ht₀ ht₁ htK htU]
    rfl
  rw [hMap, hbρ] at hQ
  exact ⟨Q, hQ, hEval⟩

end CoverSemisimpleSlice

end Langlands.KazhdanPatterson
