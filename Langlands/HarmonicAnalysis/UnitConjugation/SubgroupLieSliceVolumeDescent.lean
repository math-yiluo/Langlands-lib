import Langlands.HarmonicAnalysis.UnitConjugation.LieSliceVolumeDescent
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupLieSlicePrincipalAveraging
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupInvariantDistribution
import Langlands.BaseChange.TwistedCharacter.EmbeddedTestPushforward

/-! # Restriction and descent on the product of an open subgroup with a slice -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function MeasureTheory MeasureTheory.Measure Set _root_.Topology
open Hecke.TestFunction (pullback)
open scoped NNReal ENNReal

universe u v

/-- Test pushforward restricted to an open subset in the first factor. -/
def HasRestrictedProductPushforward {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (s : Set X) (μ : Measure X) (ν : Measure Y) (ξ : Measure Z) (p : X × Y → Z) : Prop :=
  ∃ P : SchwartzBruhat (s × Y) →ₗ[ℂ] SchwartzBruhat Z,
    SchwartzBruhat.IsTestPushforward ((μ.comap Subtype.val).prod ν) ξ
      (fun z : s × Y => p (z.1.val, z.2)) P

theorem restrictProductPushforward {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space X] [T2Space Y] [T2Space Z] [SecondCountableTopology X] [SecondCountableTopology Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [BorelSpace X] [BorelSpace Y] [BorelSpace Z]
    {s : Set X} (hs : IsOpen s) {μ : Measure X} [SFinite μ] {ν : Measure Y} [SFinite ν]
    {ξ : Measure Z} {p : X × Y → Z}
    {P : SchwartzBruhat (X × Y) →ₗ[ℂ] SchwartzBruhat Z}
    (hP : SchwartzBruhat.IsTestPushforward (μ.prod ν) ξ p P) :
    HasRestrictedProductPushforward s μ ν ξ p := by
  let ι : s × Y → X × Y := Prod.map Subtype.val id
  have hι : IsOpenEmbedding ι := hs.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have h := BaseChange.embeddedTestPushforward hι (IsOpenEmbedding.id (X := Z)) (μ.prod ν) ξ p P
    (by rw [range_id]; exact isClosed_univ)
    (by rw [show Measure.comap id ξ = ξ from Measure.comap_id ξ]; exact hP)
  have he : (μ.prod ν).comap ι = (μ.comap (Subtype.val : s → X)).prod ν := by
    have hf := hs.isOpenEmbedding_subtypeVal.measurableEmbedding
    have hg : MeasurableEmbedding (id : Y → Y) := MeasurableEmbedding.id
    apply (hf.prodMap hg).map_injective
    unfold ι
    rw [(hf.prodMap hg).map_comap, ← map_prod_map _ _ hf.measurable hg.measurable,
      hf.map_comap, Measure.map_id, range_prodMap, range_id, ← prod_restrict, restrict_univ]
  rw [he] at h
  exact ⟨_,h⟩

section Descent

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A]
  [TopologicalSpace A] (B : Subalgebra F A) [IsTopologicalRing B]
  (U : Set B)
  (hInv : ∀ (g : Bˣ) (y : B), y ∈ U → conjugationHomeomorph g y ∈ U)

include hInv in
private theorem mem_slice_conjugation_iff (g : Bˣ) (y : B) :
    conjugationHomeomorph g y ∈ U ↔ y ∈ U := by
  refine ⟨fun h => ?_, hInv g y⟩
  have h' := hInv g⁻¹ _ h
  rwa [← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one] at h'

variable [MeasurableSpace B] [BorelSpace B]

private theorem slice_conjugation_measurePreserving (hU : IsOpen U) (ν : Measure B) (g : Bˣ)
    (hg : MeasurePreserving (conjugationHomeomorph g) ν ν) :
    MeasurePreserving (conjugationHomeomorphOn U hInv g) (ν.comap Subtype.val)
      (ν.comap Subtype.val) := by
  let e := conjugationHomeomorphOn U hInv g
  let c := conjugationHomeomorph g
  let j : U → B := Subtype.val
  have hj := hU.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hpre : c ⁻¹' U = U := Set.ext (mem_slice_conjugation_iff B U hInv g)
  refine ⟨e.continuous.measurable, ?_⟩
  change (ν.comap j).map e = ν.comap j
  apply hj.map_injective
  rw [map_map hj.measurable e.continuous.measurable, show j ∘ e = c ∘ j from rfl,
    ← map_map hg.measurable hj.measurable, hj.map_comap, Subtype.range_coe, ← hpre,
    ← restrict_map hg.measurable hU.measurableSet, hg.map_eq, hpre]

variable [IsTopologicalRing A] [T2Space A] [LocallyCompactSpace A] [TotallyDisconnectedSpace A]
  [MeasurableSpace A] [BorelSpace A] [TotallyDisconnectedSpace Aˣ]
  [SecondCountableTopology Aˣ] [MeasurableSpace Aˣ] [BorelSpace Aˣ]

variable (Γ : Subgroup Aˣ) [LocallyCompactSpace Γ]

/-- The pullback to the subgroup times the slice factors through subgroup Haar,
with the second factor invariant under slice units mapping to the subgroup. -/
theorem exists_subgroupInvariantSliceDistribution
    (hU : IsOpen U) (μ : Measure A) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (μG : Measure Γ) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    (ν : Measure B) [SFinite (ν.comap (Subtype.val : U → B))]
    (hμ : ∀ g : Aˣ, MeasurePreserving (conjugationHomeomorph g) μ μ)
    (hν : ∀ g : Bˣ, MeasurePreserving (conjugationHomeomorph g) ν ν)
    (p : Γ × U → A) (hp : ∀ z, p z = conjugationHomeomorph z.1.val z.2.val.val)
    (P : SchwartzBruhat (Γ × U) →ₗ[ℂ] SchwartzBruhat A)
    (hP : SchwartzBruhat.IsTestPushforward (μG.prod (ν.comap Subtype.val)) μ p P)
    (D : Distribution A) (hD : IsSubgroupConjugationInvariant Γ D) :
    ∃ T : Distribution U, D.comp P = Distribution.tensor (Distribution.ofMeasure μG) T ∧
      ∀ g ∈ sliceUnitSubgroup B Γ, Distribution.pushforward (conjugationHomeomorphOn U hInv g) T = T := by
  have : SecondCountableTopology Γ := IsEmbedding.subtypeVal.secondCountableTopology
  let ρ := ν.comap (Subtype.val : U → B)
  let Q := D.comp P
  have hLeft : Distribution.IsLeftInvariantInFirstFactor Q := by
    intro a
    let e := (Homeomorph.mulLeft a).prodCongr (Homeomorph.refl U)
    have he : MeasurePreserving e (μG.prod ρ) (μG.prod ρ) :=
      (measurePreserving_mul_left μG a).prod (MeasurePreserving.id ρ)
    have hcomp (z : Γ × U) : p (e z) = conjugationHomeomorph a.val (p z) := by
      rw [hp, hp]
      exact conjugationHomeomorph_mul a.val z.1.val z.2.val.val
    ext f
    change D (P (pullback e f)) = D (P f)
    rw [hP.pullback (μG.prod ρ) μ e (conjugationHomeomorph a.val) he (hμ a.val) hcomp,
      ← Distribution.pushforward_apply, hD a.val a.property]
  obtain ⟨T, hT, _⟩ := Distribution.haarTensorFactorization μG Q hLeft
  refine ⟨T, hT, fun g hg => ?_⟩
  let j : Γ := ⟨Units.map B.val.toMonoidHom g, hg⟩
  let e := (Homeomorph.mulRight j⁻¹).prodCongr (conjugationHomeomorphOn U hInv g)
  apply Distribution.pushforward_eq_of_haarTensor_symmetry μG hT j⁻¹
  have he : MeasurePreserving e (μG.prod ρ) (μG.prod ρ) :=
    (measurePreserving_mul_right μG j⁻¹).prod
      (slice_conjugation_measurePreserving B U hInv hU ν g (hν g))
  have hcomp (z : Γ × U) : p (e z) = (Homeomorph.refl A) (p z) := by
    rw [hp, hp]
    change conjugationHomeomorph (z.1.val * j.val⁻¹) (conjugationHomeomorph j.val z.2.val.val) =
      conjugationHomeomorph z.1.val z.2.val.val
    rw [← conjugationHomeomorph_mul, inv_mul_cancel_right]
  ext f
  change D (P (pullback e f)) = D (P f)
  rw [hP.pullback (μG.prod ρ) μ e (Homeomorph.refl A) he (MeasurePreserving.id μ) hcomp]
  congr 1

end Descent

end Langlands.HarmonicAnalysis.UnitConjugation
