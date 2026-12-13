import Langlands.Covering.KazhdanPatterson.KPEllipticTorusCompactWindow
import Langlands.BaseChange.CentralQuotientWindowMeasure
import Langlands.BaseChange.EllipticCentralOrbitalFubini
import Langlands.Global.SplitCoverLeftCosetProjection

/-! # The finite projection between the two central quotients -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange MeasureTheory Set _root_.Topology
open NormalizedTwoCocycle.Extension (projection projection_surjective sectionMap projection_sectionMap)
open GeneralLinear (scalar)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] {r n : ℕ}
  (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

local notation "E" => G.Extension
local notation "B" => GeneralLinear r F
local notation "Q" => E ⧸ Subgroup.center E
local notation "P" => B ⧸ Subgroup.center B
local notation "U" => Fˣ ⧸ MonoidHom.range (powMonoidHom (α := Fˣ) n)

/-- The natural projection from the cover modulo its full center to the linear group
modulo scalars. -/
def kpCentralQuotientProjection : Q →* P :=
  QuotientGroup.map _ _ (projection G) (fun _ hz => G.right_mem_center hz)

@[simp] theorem kpCentralQuotientProjection_mk (g : E) :
    kpCentralQuotientProjection G (QuotientGroup.mk g) = QuotientGroup.mk (projection G g) := rfl

theorem kpCentralQuotientProjection_surjective : Function.Surjective (kpCentralQuotientProjection G) := by
  intro q
  induction q using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨x, rfl⟩ := projection_surjective G g
    exact ⟨QuotientGroup.mk x, rfl⟩

theorem projection_centralConj (g : E) (q : Q) :
    projection G (centralConj g q) = centralConj (projection G g) (kpCentralQuotientProjection G q) := by
  induction q using QuotientGroup.induction_on with
  | H x => rw [kpCentralQuotientProjection_mk, centralConj_mk, centralConj_mk, map_mul, map_mul, map_inv]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Only the scalar power classes are needed to represent the kernel. -/
theorem finite_ker_kpCentralQuotientProjection (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) :
    ((kpCentralQuotientProjection G).ker : Set Q).Finite := by
  have : (powMonoidHom (α := Fˣ) n).range.FiniteIndex :=
    GaloisCohomology.Local.finiteIndex_range_powMonoidHom hn
  let f : U → Q := fun q => QuotientGroup.mk (sectionMap G (scalar q.out))
  apply (Set.finite_range f).subset
  intro t
  induction t using QuotientGroup.induction_on with
  | H g =>
    intro ht
    have hz : projection G g ∈ Subgroup.center B := (QuotientGroup.eq_one_iff _).mp ht
    obtain ⟨a, ha⟩ := exists_scalar_of_mem_center F r hz
    let q : U := QuotientGroup.mk a
    obtain ⟨b, hb⟩ := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
    change b ^ n = q.out⁻¹ * a at hb
    refine ⟨q, QuotientGroup.eq.mpr ?_⟩
    let x := (sectionMap G (scalar q.out))⁻¹ * g
    let z := scalarPowerLift G n b
    have hx : x * z⁻¹ ∈ (projection G).ker := by
      change projection G (x * z⁻¹) = 1
      unfold x z
      rw [map_mul, map_inv, projection_scalarPowerLift, map_mul, map_inv, projection_sectionMap,
        ← ha, hb, map_mul, map_inv, mul_inv_cancel]
    have hxz : x * z⁻¹ * z ∈ Subgroup.center E := (Subgroup.center E).mul_mem
      (G.ker_projection_le_center hx) (scalarPowerLift_mem_center G n hA b)
    rw [inv_mul_cancel_right] at hxz
    exact hxz

variable (D : LocalSplitData (projection G))

include D in
theorem continuous_kpCentralQuotientProjection :
    letI := D.topology
    Continuous (kpCentralQuotientProjection G) := by
  let := D.topology
  have := D.isTopologicalGroup
  apply QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr
  exact QuotientGroup.continuous_mk.comp D.continuous_projection

include D in
theorem isOpenMap_kpCentralQuotientProjection :
    letI := D.topology
    IsOpenMap (kpCentralQuotientProjection G) := by
  let := D.topology
  have := D.isTopologicalGroup
  intro S hS
  have he : kpCentralQuotientProjection G '' S =
      (QuotientGroup.mk : B → P) '' (projection G '' ((QuotientGroup.mk : E → Q) ⁻¹' S)) := by
    rw [Set.image_image]
    change _ = (kpCentralQuotientProjection G ∘ (QuotientGroup.mk : E → Q)) '' _
    rw [Set.image_comp, Set.image_preimage_eq _ QuotientGroup.mk_surjective]
  rw [he]
  exact QuotientGroup.isOpenMap_coe _ (D.isOpenMap_projection _
    (hS.preimage QuotientGroup.continuous_mk))

include D in
theorem isProperMap_kpCentralQuotientProjection (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) :
    letI := D.topology
    IsProperMap (kpCentralQuotientProjection G) := by
  let := D.topology
  have := D.isTopologicalGroup
  exact Global.isProperMap_groupHom_of_finiteKernel (continuous_kpCentralQuotientProjection G D)
    (isOpenMap_kpCentralQuotientProjection G D) (kpCentralQuotientProjection_surjective G)
    (finite_ker_kpCentralQuotientProjection G hn hA)

include D in
theorem isHaarMeasure_map_kpCentralQuotientProjection (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) :
    letI := D.topology
    ∀ [MeasurableSpace Q] [BorelSpace Q] [MeasurableSpace P] [BorelSpace P]
      (μ : Measure Q) [μ.IsHaarMeasure], (μ.map (kpCentralQuotientProjection G)).IsHaarMeasure := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have hZ : IsClosed (Subgroup.center B : Set B) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  intro _ _ _ _ μ _
  exact Measure.isHaarMeasure_map μ _ (continuous_kpCentralQuotientProjection G D)
    (kpCentralQuotientProjection_surjective G)
    (isProperMap_iff_tendsto_cocompact.mp (isProperMap_kpCentralQuotientProjection G D hn hA)).2

end Langlands.KazhdanPatterson
