import Langlands.Covering.KazhdanPatterson.KPRegularStarDistribution
import Langlands.HarmonicAnalysis.Distribution.Haar
import Langlands.HarmonicAnalysis.AlgebraicIntegrand

/-! # Local values from a comparison of distributions on regular star tests -/

noncomputable section

namespace Langlands.KazhdanPatterson

open JacquetLanglands HarmonicAnalysis MeasureTheory Set _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
open Hecke.TestFunction (characteristic characteristic_apply)

attribute [local instance] trivialCoefficientAction

theorem kpLocalValueOfIndicators {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [IsFiniteMeasureOnCompacts ν] (Θ : Distribution X) (x : X) (a : ℂ)
    (U : Set X) (hu : IsOpen U) (hx : x ∈ U)
    (h : ∀ J : Set X, ∀ ho : IsClopen J, ∀ hc : IsCompact J, J ⊆ U →
      Θ (characteristic ho hc) = a * (ν.real J : ℂ)) : HasLocalValue ν Θ x a := by
  classical
  refine ⟨U, hu, hx, ?_⟩
  intro f hf
  let S := {c : ℂ | c ∈ range f ∧ c ≠ 0}
  have hs : S.Finite := (finite_range_of_locallyConstant_of_hasCompactSupport
    f.locallyConstant f.hasCompactSupport).subset fun _ hc => hc.1
  let : Fintype S := hs.fintype
  let J (c : S) := {y | f y = c.val}
  have ho (c : S) : IsClopen (J c) := f.locallyConstant.isClopen_fiber c.val
  have hc (c : S) : IsCompact (J c) := Hecke.TestFunction.isCompact_fiber f c.property.2
  have he : f = ∑ c : S, c.val • characteristic (ho c) (hc c) := by
    apply Hecke.TestFunction.ext
    intro y
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul, characteristic_apply]
    symm
    by_cases hy : f y = 0
    · rw [hy]
      refine Finset.sum_eq_zero fun c _ => ?_
      have hn : y ∉ J c := fun hc => c.property.2 (hc.symm.trans hy)
      rw [indicator_of_notMem hn, mul_zero]
    let c : S := ⟨f y, ⟨y, rfl⟩, hy⟩
    rw [Finset.sum_eq_single c, indicator_of_mem (show y ∈ J c from rfl), mul_one]
    · intro d _ hd
      have hn : y ∉ J d := fun h => hd (Subtype.ext h.symm)
      rw [indicator_of_notMem hn, mul_zero]
    · simp
  change Θ f = a * Distribution.ofMeasure ν f
  rw [he, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hj : J c ⊆ U := fun _ hy => hf (show _ ≠ 0 from hy.symm ▸ c.property.2)
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, h _ _ _ hj,
    Distribution.ofMeasure_apply, mul_left_comm (c.val : ℂ)]
  simp only [characteristic_apply, integral_indicator_const _ (ho c).isOpen.measurableSet,
    Complex.real_smul, mul_one]

/-- A scalar comparison for star pullbacks gives an explicit local value of
the covering distribution at every corrected star over a regular power. -/
def KPRegularStarLocalValueStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {r n : ℕ} [Fintype (rootsOfUnity n F)] (hn : (n : F) ≠ 0)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    let τ := κ.pointwiseMul (determinantTwist H c)
    ∀ D : LocalSplitData (projection τ),
    letI := D.topology
    letI := D.isTopologicalGroup
    ∀ [MeasurableSpace (GeneralLinear r F)] [BorelSpace (GeneralLinear r F)]
      [MeasurableSpace τ.Extension] [BorelSpace τ.Extension]
      (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      (ν : Measure τ.Extension) [ν.IsHaarMeasure]
      (Θ : Distribution (GeneralLinear r F)) (Θt : Distribution τ.Extension) (C : ℂ)
      (b : GeneralLinear r F → ℂ) (x : GeneralLinear r F), IsRegularSemisimple (x ^ n) →
    (∀ t, t ^ n = x ^ n → HasLocalValue μ Θ t (b t)) →
    (∃ U : Set τ.Extension, IsOpen U ∧ kpTwistedStarMap hn κ H c x ∈ U ∧
      InjOn (projection τ) U ∧ ∀ J ⊆ U, μ (projection τ '' J) = ν J) →
    (∀ ft : SchwartzBruhat τ.Extension,
      (∀ y, ft y ≠ 0 → y ∈ determinantPowerPreimage τ n ∧ IsRegularSemisimple (projection τ y)) →
      ∃ f : SchwartzBruhat (GeneralLinear r F),
        (∀ z, f z = kpStarPullback hn κ H c ε ft z) ∧ Θt ft = C * Θ f) →
    HasLocalValue ν Θt (kpTwistedStarMap hn κ H c x)
      (C / ((kpWeylDiscriminantFactor (x ^ n) : ℂ) *
        (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r) *
        ∑ᶠ (t : GeneralLinear r F) (_ : t ^ n = x ^ n),
          (kpWeylDiscriminantFactor t : ℂ) * b t * (ε.val (kpTwistedStarLiftRatio hn κ H c x t) : ℂ))

theorem kpRegularStarLocalValue : KPRegularStarLocalValueStatement := by
  intro F _ _ _ _ _ r n _ hn κ H c ε τ D
  let := D.topology
  have := D.isTopologicalGroup
  intro _ _ _ _ μ _ _ ν _ Θ Θt C b x hx hb hvol htr
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  obtain ⟨U, hU, hUx, hi, hμ⟩ := hvol
  let s := kpTwistedStarMap hn κ H c x
  have hp : projection τ s = x ^ n := projection_kpTwistedStarMap hn κ H c x
  have hs : s ∈ determinantPowerPreimage τ n := by
    change projection τ s ∈ determinantPowerSubgroup n r F
    rw [hp, mem_determinantPowerSubgroup, map_pow]
    exact ⟨_, rfl⟩
  have hr : IsRegularSemisimple (projection τ s) := hp.symm ▸ hx
  have ho : IsOpen (determinantPowerPreimage τ n : Set τ.Extension) :=
    (determinantPowerPreimageOpenSubgroup n τ hn D).isOpen
  obtain ⟨A, hAc, hA, hAx, hAU⟩ := exists_isCompact_isClopen_subset
    (hU.inter (ho.inter ((BaseChange.isOpen_regularSemisimple (F := F) r).preimage
      D.continuous_projection))) (show s ∈ _ from ⟨hUx, hs, hr⟩)
  obtain ⟨V, hV, hv⟩ := kpRegularStarDistribution hn κ H c ε D μ Θ b x hx hb A hA hAc hAx
    (hi.mono (hAU.trans inter_subset_left))
  refine kpLocalValueOfIndicators ν Θt s _ (A ∩ projection τ ⁻¹' interior V)
    (hA.isOpen.inter (isOpen_interior.preimage D.continuous_projection))
    ⟨hAx, show projection τ s ∈ interior V by rw [hp]; exact mem_interior_iff_mem_nhds.mpr hV⟩ ?_
  intro J hJ hJc hsub
  have hJA := hsub.trans inter_subset_left
  have hJU := hJA.trans (hAU.trans inter_subset_left)
  have hJV : projection τ '' J ⊆ V := image_subset_iff.mpr
    (hsub.trans (inter_subset_right.trans (preimage_mono interior_subset)))
  obtain ⟨f, hf, he⟩ := htr (characteristic hJ hJc) (by
    intro y hy
    have hy' : y ∈ J := (Hecke.TestFunction.support_characteristic hJ hJc).subset hy
    exact (hAU (hJA hy')).2)
  have h := hv J hJ.isOpen hJc hJA hJV f hf
  rw [show μ.real (projection τ '' J) = ν.real J from congrArg ENNReal.toReal (hμ J hJU)] at h
  have hn0 : (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (AbsoluteValue.pos _ hn).ne'
  have hd := (kpWeylFactor_regular hx).1
  rw [he]
  field_simp
  linear_combination C * h

end Langlands.KazhdanPatterson
