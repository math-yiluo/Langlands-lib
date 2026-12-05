import Langlands.MeasureTheory.Function.LpIsometryFamilyContinuity
import Langlands.Shimura.Unitary.HarrisBallInduced
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! # Continuity of the induced action on the negative ball

The invariant measure is locally finite on the open ball. Restriction to this subtype
allows the use of continuity of measure-preserving pullback in `Lp`. The stabilizer
multipliers are continuous by dominated convergence.
-/

noncomputable section

open Matrix MeasureTheory

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ}

local notation "V" => (Fin r → ℂ)
local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "J" => signatureMatrix (r + 1) r
local notation "B" => HarrisNegativeBall r

/-- The invariant measure on the open negative ball as a subtype. -/
def ballMeasureOnSubtype (r : ℕ) : Measure (HarrisNegativeBall r) :=
  (ballMeasure r).comap Subtype.val

theorem measurePreserving_ballSubtype_val :
    MeasurePreserving (Subtype.val : B → V) (ballMeasureOnSubtype r) (ballMeasure r) :=
  ⟨measurable_subtype_coe, by
    rw [ballMeasureOnSubtype, map_comap_subtype_coe measurableSet_harrisNegativeBallSet,
      Measure.restrict_eq_self_of_ae_mem ae_mem_harrisNegativeBallSet]⟩

instance : IsFiniteMeasureOnCompacts (ballMeasureOnSubtype r) where
  lt_top_of_isCompact K hK := by
    rw [ballMeasureOnSubtype,
      (MeasurableEmbedding.subtype_coe measurableSet_harrisNegativeBallSet).comap_apply]
    exact ballMeasure_lt_top_of_isCompact (hK.image continuous_subtype_val)
      (fun _ ⟨z, _, h⟩ => h ▸ z.2)

instance : IsLocallyFiniteMeasure (ballMeasureOnSubtype r) := by
  let : LocallyCompactSpace B := (isOpen_harrisNegativeBallSet r).locallyCompactSpace
  infer_instance

private theorem mem_ballCoordinateDomain {a : A} (ha : star a * J * a = J)
    {z : V} (hz : z ∈ harrisNegativeBallSet r) : (a, z) ∈ harrisBallCoordinateDomain r :=
  (mem_harrisBallCoordinateDomain_iff a z).mpr
    (ballDenom_ne_zero ha ((mem_harrisNegativeBallSet_iff z).mp hz))

/-- The fractional map on the negative ball, with both its domain and codomain restricted
to the open ball. -/
def ballCoordinatesMap {a : A} (ha : star a * J * a = J) : C(B, B) where
  toFun z := ⟨harrisBallCoordinates (a, z.val), harrisBallCoordinates_mem ha z.2⟩
  continuous_toFun := continuous_induced_rng.2 (continuousOn_harrisBallCoordinates.comp_continuous
    (continuous_const.prodMk continuous_subtype_val) (fun z => mem_ballCoordinateDomain ha z.2))

theorem measurePreserving_ballCoordinatesMap {a : A} (ha : star a * J * a = J) :
    MeasurePreserving (ballCoordinatesMap ha) (ballMeasureOnSubtype r) (ballMeasureOnSubtype r) := by
  have hmap := (ballCoordinatesMap ha).continuous.measurable
  have hval := measurePreserving_ballSubtype_val (r := r)
  have hambient := measurePreserving_harrisBallCoordinates ha
  refine ⟨hmap, (MeasurableEmbedding.subtype_coe measurableSet_harrisNegativeBallSet).map_injective ?_⟩
  rw [Measure.map_map hval.measurable hmap]
  change Measure.map ((fun z => harrisBallCoordinates (a, z)) ∘ (Subtype.val : B → V))
    (ballMeasureOnSubtype r) = _
  rw [← Measure.map_map hambient.measurable hval.measurable, hval.map_eq, hambient.map_eq]

variable {Y F : Type*} [TopologicalSpace Y] [NormedAddCommGroup F] [NormedSpace ℂ F]

local notation "L²" => Lp F 2 (ballMeasure r)

private theorem continuous_ballCoordinatesMap {a : Y → A}
    (ha : ∀ y, star (a y) * J * a y = J) (hc : Continuous a) :
    Continuous (fun y => ballCoordinatesMap (ha y)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_induced_rng.2
  exact continuousOn_harrisBallCoordinates.comp_continuous
    ((hc.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
    (fun p : Y × B => mem_ballCoordinateDomain (ha p.1) p.2.2)

private theorem continuous_ballLpPullback {a : Y → A}
    (ha : ∀ y, star (a y) * J * a y = J) (hc : Continuous a) :
    Continuous (fun p : Y × L² => Lp.compMeasurePreserving _
      (measurePreserving_harrisBallCoordinates (ha p.1)) p.2) := by
  let R : L² →ₗᵢ[ℂ] Lp F 2 (ballMeasureOnSubtype r) :=
    Lp.compMeasurePreservingₗᵢ ℂ _ measurePreserving_ballSubtype_val
  apply R.isometry.isEmbedding.continuous_iff.mpr
  have he (p : Y × L²) :
      R (Lp.compMeasurePreserving _ (measurePreserving_harrisBallCoordinates (ha p.1)) p.2) =
        Lp.compMeasurePreserving _ (measurePreserving_ballCoordinatesMap (ha p.1)) (R p.2) := by
    change Lp.compMeasurePreserving _ measurePreserving_ballSubtype_val
      (Lp.compMeasurePreserving _ (measurePreserving_harrisBallCoordinates (ha p.1)) p.2) =
        Lp.compMeasurePreserving _ (measurePreserving_ballCoordinatesMap (ha p.1))
          (Lp.compMeasurePreserving _ measurePreserving_ballSubtype_val p.2)
    rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
    rfl
  simp_rw [Function.comp_def, he]
  let : LocallyCompactSpace B := (isOpen_harrisNegativeBallSet r).locallyCompactSpace
  exact (R.continuous.comp continuous_snd).compMeasurePreservingLp
    ((continuous_ballCoordinatesMap ha hc).comp continuous_fst)
    (fun p : Y × L² => measurePreserving_ballCoordinatesMap (ha p.1)) (by simp)

variable {H : Type*} [Group H] [TopologicalSpace H] [ContinuousInv H] [FirstCountableTopology H]

/-- If the matrices vary continuously with the group element, the induced action is
jointly continuous in the group and `L²` variables. -/
theorem continuous_ballInduced (m : H →* A) (hm : ∀ g, star (m g) * J * m g = J)
    (hc : Continuous m) (τ : BallStabilizerAction r F) :
    Continuous (fun p : H × L² => ballInduced m hm τ p.1 p.2) := by
  have hInv : Continuous (fun g : H => (m g)⁻¹) :=
    (hc.comp continuous_inv).congr (fun g =>
      (Matrix.inv_eq_left_inv
        (show m g⁻¹ * m g = 1 by rw [← map_mul, inv_mul_cancel, map_one])).symm)
  let M (g : H) (z : V) := τ.toFun (ballCocycle (m g) z)
  have hM (g : H) : AEStronglyMeasurable (M g) (ballMeasure r) := by
    have ht : ContinuousOn (M g) (harrisNegativeBallSet r) :=
      τ.continuousOn.comp (continuousOn_ballCocycle (hm g)) (fun _ hz => ballCocycle_mem (hm g) hz)
    exact (ht.aestronglyMeasurable measurableSet_harrisNegativeBallSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hiso (g : H) : ∀ᵐ z ∂ballMeasure r, ∀ v, ‖M g z v‖ = ‖v‖ :=
    ae_mem_harrisNegativeBallSet.mono (fun _ hz => τ.norm_map (ballCocycle_mem (hm g) hz))
  have hcont : ∀ᵐ z ∂ballMeasure r, ∀ v, Continuous (fun g => M g z v) := by
    filter_upwards [ae_mem_harrisNegativeBallSet] with z hz
    intro v
    have hb : Continuous (fun g => harrisBallCoordinates ((m g)⁻¹, z)) :=
      continuousOn_harrisBallCoordinates.comp_continuous (hInv.prodMk continuous_const)
        (fun g => mem_ballCoordinateDomain (inv_preserves (hm g)) hz)
    have hk : Continuous (fun g => ballCocycle (m g) z) :=
      (continuous_const.mul hc).mul (continuousOn_ballReflection.comp_continuous hb
        (fun g => harrisBallCoordinates_mem (inv_preserves (hm g)) hz))
    exact (τ.continuousOn.comp_continuous hk (fun g => ballCocycle_mem (hm g) hz)).clm_apply
      continuous_const
  exact (Langlands.continuous_isometryFamilyLp M hM hiso hcont).comp
    (continuous_fst.prodMk (continuous_ballLpPullback (fun g => inv_preserves (hm g)) hInv))

end Langlands.Shimura
