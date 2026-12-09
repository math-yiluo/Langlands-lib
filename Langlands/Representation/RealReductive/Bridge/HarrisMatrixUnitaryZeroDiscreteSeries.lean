import Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryHarishChandraModule

/-! # Harris matrix realizations as discrete series of `⁰G` for `U(n - 1, 1)`

For the inner-type group `U(n - 1, 1)` (`clozelNoncompactUnitary n`), the subgroup `⁰G` carries
its own linear real reductive structure `R₀ = (clozelNoncompactUnitary n).zeroReductive _`. This
module shows that `⁰G` of `R₀` is all of `⁰G`, identifies `U(n - 1, 1)` with it, and transfers
irreducibility and the matrix discrete-series test of a Harris matrix realization to the
representation `harrisMatrixZeroRepresentation T` of `⁰G`.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.KottwitzReal

universe u u' v h

/-- If `⁰G = G`, then for every linear real reductive structure on `⁰G` its own split kernel is
all of `⁰G`: a continuous character of `⁰G` is a continuous character of `G`. -/
theorem RealReductiveGroup.zeroGroup_eq_top_of_zeroGroup_eq_top {𝔸 : Type u} [Ring 𝔸]
    [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {𝔹 : Type u'} [Ring 𝔹] [Algebra ℝ 𝔹] [FiniteDimensional ℝ 𝔹] [TopologicalSpace 𝔹]
    [IsModuleTopology ℝ 𝔹] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (hR : R.zeroGroup = ⊤) (S : RealReductiveGroup 𝔹 R.zeroGroup) :
    S.zeroGroup = ⊤ := by
  refine (Subgroup.eq_top_iff' _).mpr fun g => ?_
  rw [S.mem_zeroGroup]
  intro χ hχ
  have hmem (x : G) : x ∈ R.zeroGroup := by
    rw [hR]
    exact Subgroup.mem_top x
  let χ' : G →* ℝˣ :=
    { toFun := fun x => χ ⟨x, hmem x⟩
      map_one' := χ.map_one
      map_mul' := fun x y => χ.map_mul ⟨x, hmem x⟩ ⟨y, hmem y⟩ }
  have hχ' : Continuous χ' := hχ.comp (continuous_id.subtype_mk _)
  exact (R.mem_zeroGroup.mp (hmem (g : G))) χ' hχ'

variable (n : ℕ)

local notation "G" => ↥(ClozelRealPlace.noncompactInvolution n).unitary
local notation "R₀" => (clozelNoncompactUnitary n).zeroReductive
  (clozelNoncompactUnitary_isInnerType n)

/-- For `U(n - 1, 1)`, the split kernel of the structure `R₀` on `⁰G` is all of `⁰G`. -/
theorem clozelNoncompactUnitary_zeroReductive_zeroGroup_eq_top : (R₀).zeroGroup = ⊤ :=
  (clozelNoncompactUnitary n).zeroGroup_eq_top_of_zeroGroup_eq_top
    (clozelNoncompactUnitary_zeroGroup_eq_top n) _

theorem mem_clozelNoncompactUnitary_zeroReductive_zeroGroup
    (g : (clozelNoncompactUnitary n).zeroGroup) : g ∈ (R₀).zeroGroup := by
  rw [clozelNoncompactUnitary_zeroReductive_zeroGroup_eq_top]
  exact Subgroup.mem_top g

/-- The identification of `U(n - 1, 1)` with the split kernel `⁰G` of `R₀`. -/
def harrisZeroGroupEquiv : G ≃ₜ* (R₀).zeroGroup where
  toFun g := ⟨⟨g, mem_clozelNoncompactUnitary_zeroGroup n g⟩,
    mem_clozelNoncompactUnitary_zeroReductive_zeroGroup n _⟩
  invFun g := ((g : (clozelNoncompactUnitary n).zeroGroup) : G)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_id.subtype_mk _).subtype_mk _
  continuous_invFun := continuous_subtype_val.comp continuous_subtype_val

@[simp]
theorem coe_harrisZeroGroupEquiv (g : G) :
    (((harrisZeroGroupEquiv n g : (R₀).zeroGroup) : (clozelNoncompactUnitary n).zeroGroup) : G) =
      g :=
  rfl

/-- The image of a Haar measure on `U(n - 1, 1)` is a Haar measure on `⁰G` of `R₀`. -/
theorem isHaarMeasure_map_harrisZeroGroupEquiv [MeasurableSpace (R₀).zeroGroup]
    [BorelSpace (R₀).zeroGroup] (μ : Measure G) [μ.IsHaarMeasure] :
    (μ.map (harrisZeroGroupEquiv n)).IsHaarMeasure :=
  ContinuousMulEquiv.isHaarMeasure_map μ _

variable {n}

/-- The representation of `⁰G` given by a Harris matrix realization is irreducible. -/
theorem harrisMatrixZeroRepresentation_isIrreducible
    (T : HarrisMatrixRealRepresentation.{0, h} n Unit ()) :
    (harrisMatrixZeroRepresentation T).IsIrreducible :=
  ⟨T.irreducible.1, fun W hW hstable => T.irreducible.2 W hW fun g w hw =>
    hstable ⟨g, mem_clozelNoncompactUnitary_zeroGroup n g⟩ w hw⟩

/-- A Harris matrix realization that passes the matrix discrete-series test for `μ` is a
discrete series of `R₀` for the image of `μ` on `⁰G`. -/
theorem isDiscreteSeries_harrisMatrixZeroRepresentation [MeasurableSpace (R₀).zeroGroup]
    [BorelSpace (R₀).zeroGroup] (T : HarrisMatrixRealRepresentation.{0, h} n Unit ())
    (μ : Measure G) (hT : IsHarrisMatrixDiscreteSeries n Unit () T.action μ) :
    IsDiscreteSeries (R₀) (harrisMatrixZeroRepresentation T) (μ.map (harrisZeroGroupEquiv n)) := by
  obtain ⟨hU, hL⟩ := hT
  refine ⟨fun g x y => hU _ x y, fun v hv w hw => ?_⟩
  have hv' := (mem_kFiniteVectors_zeroReductive_iff T v).mp hv
  have hw' := (mem_kFiniteVectors_zeroReductive_iff T w).mp hw
  have he : AEMeasurable (harrisZeroGroupEquiv n) μ :=
    (harrisZeroGroupEquiv n).continuous.measurable.aemeasurable
  exact (memLp_map_measure_iff
    (continuous_coefficient (R₀) (harrisMatrixZeroRepresentation T) v w).aestronglyMeasurable
    he).mpr (hL ⟨v, hv'⟩ ⟨w, hw'⟩)

end Langlands.RealReductive
