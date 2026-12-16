import Langlands.Endoscopy.ActionOrbital
import Langlands.Analysis.Local.QuotientCosetSum
import Langlands.Analysis.Local.CompactOpenIndexHaarProof

/-! # Unit orbital integrals and stabilizer indices

A finite disjoint decomposition of the support gives both integrability and
an integral formula. Comparing the Haar volumes of nested compact open
subgroups converts each summand into a reciprocal index after scaling.
-/

namespace Langlands.Endoscopy.ActionOrbital
open MeasureTheory QuotientIntegration MulAction

universe u v

variable {G : Type u} [Group G] {X : Type v} [MulAction G X] {x : X}
  {K H : Subgroup G} {U : Set X} {S : Finset G}

private theorem orbitFunction_eq_sum_indicator (hS : IsUnitTransversal G x K U S) :
    orbitFunction G x (unitTest U) = fun q => ∑ g ∈ S,
      (cosetImage (stabilizer G x) K g).indicator (fun _ => (1 : ℂ)) q := by
  classical
  funext q
  induction q using Quotient.inductionOn with
  | _ a =>
    change U.indicator (fun _ => (1 : ℂ)) (a⁻¹ • x) = _
    by_cases h : a⁻¹ • x ∈ U
    · obtain ⟨g, hg, hq⟩ := (hS.2 a).mp h
      rw [Set.indicator_of_mem h, Finset.sum_eq_single_of_mem g hg, Set.indicator_of_mem hq]
      intro r hr hrne
      exact Set.indicator_of_notMem (fun hh => Set.disjoint_left.mp (hS.1 hr hg hrne) hh hq) _
    · rw [Set.indicator_of_notMem h]
      exact (Finset.sum_eq_zero fun g hg =>
        Set.indicator_of_notMem (fun hq => h ((hS.2 a).mpr ⟨g, hg, hq⟩)) _).symm

private theorem coe_cosetStabilizer (H K : Subgroup G) (g : G) :
    (cosetStabilizer G H K g : Set H) = conjugateIntersection H K g := by
  ext a
  change g⁻¹ * a.val * (g⁻¹)⁻¹ ∈ K ↔ g⁻¹ * a.val * g ∈ K
  rw [inv_inv]

variable [TopologicalSpace G] [IsTopologicalGroup G]

private theorem isCompact_cosetStabilizer (hH : IsClosed (H : Set G))
    (hKc : IsCompact (K : Set G)) (g : G) : IsCompact (cosetStabilizer G H K g : Set H) := by
  rw [coe_cosetStabilizer]
  exact hH.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((Homeomorph.mulLeft g⁻¹).isCompact_preimage.mpr
      ((Homeomorph.mulRight g).isCompact_preimage.mpr hKc))

private theorem relIndex_pos_and_volume_ratio [MeasurableSpace H] [BorelSpace H] (dt : Measure H)
    [dt.IsHaarMeasure] (hH : IsClosed (H : Set G))
    (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    (L : Subgroup H) (hLo : IsOpen (L : Set H)) (g : G) (hle : L ≤ cosetStabilizer G H K g) :
    0 < L.relIndex (cosetStabilizer G H K g) ∧
      (dt.real (L : Set H) : ℂ) * (dt.real (conjugateIntersection H K g) : ℂ)⁻¹ =
        (L.relIndex (cosetStabilizer G H K g) : ℂ)⁻¹ := by
  have hco : IsOpen (cosetStabilizer G H K g : Set H) := by
    rw [coe_cosetStabilizer]
    exact hKo.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  have hm := Haar.relIndex_mul_measure dt _ L (isCompact_cosetStabilizer hH hKc g) hco hLo hle
  have hr := congrArg ENNReal.toReal hm
  rw [coe_cosetStabilizer, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hr
  change (L.relIndex (cosetStabilizer G H K g) : ℝ) * dt.real (L : Set H) =
    dt.real (conjugateIntersection H K g) at hr
  have hp := measureReal_conjugateIntersection_pos (μH := dt) hH hKo hKc g
  have hne : L.relIndex (cosetStabilizer G H K g) ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, zero_mul] at hr
    exact hp.ne hr
  refine ⟨Nat.pos_of_ne_zero hne, ?_⟩
  have hc : (dt.real (conjugateIntersection H K g) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hi : (L.relIndex (cosetStabilizer G H K g) : ℂ) ≠ 0 := by exact_mod_cast hne
  rw [← div_eq_mul_inv, ← one_div, div_eq_div_iff hc hi, one_mul, mul_comm]
  exact_mod_cast hr

/-- For a unit transversal, the orbital integral sums reciprocal stabilizer volumes.
Scaling by the volume of a common compact open subgroup gives reciprocal indices. -/
theorem unitMass : UnitMassStatement.{u,v} := by
  intro G _ _ _ _ _ _ X _ x H hH _ _ _ _ dg _ dt _ _ ν hν K hKo hKc hK U S hS
  have hreg := hν.regular
  have hmeas (g : G) : MeasurableSet (cosetImage H K g) :=
    (isOpen_cosetImage H hKo g).measurableSet
  have hint (g : G) : Integrable ((cosetImage H K g).indicator (fun _ => (1 : ℂ))) ν := by
    rw [integrable_indicator_iff (hmeas g)]
    exact integrableOn_const (isCompact_cosetImage H hKc g).measure_lt_top.ne
  have hunit : dg.real (K : Set G) = 1 := by rw [measureReal_def, hK, ENNReal.toReal_one]
  have he : orbitalIntegral G x ν (unitTest U) =
      ∑ g ∈ S, (dt.real (conjugateIntersection H K g) : ℂ)⁻¹ := by
    unfold orbitalIntegral
    rw [orbitFunction_eq_sum_indicator hS, integral_finsetSum _ (fun g _ => hint g)]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hp := measureReal_conjugateIntersection_pos (μH := dt) hH hKo hKc g
    rw [integral_indicator_const _ (hmeas g), Complex.real_smul,
      measureReal_cosetImage_eq_div hν hKo hKc g hp.ne', measureReal_cosetSet,
      hunit, one_div, Complex.ofReal_inv, mul_one]
  refine ⟨?_, he, ?_⟩
  · rw [orbitFunction_eq_sum_indicator hS]
    exact integrable_finsetSum S (fun g _ => hint g)
  · intro L hLo _ hle
    have hratio := fun g hg =>
      relIndex_pos_and_volume_ratio dt hH hKo hKc L hLo g (hle g hg)
    refine ⟨fun g hg => (hratio g hg).1, ?_⟩
    rw [he, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun g hg => (hratio g hg).2)

end Langlands.Endoscopy.ActionOrbital
