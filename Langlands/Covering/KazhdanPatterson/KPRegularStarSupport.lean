import Langlands.Covering.KazhdanPatterson.KPRegularStarDistribution

/-! # Local support of the corrected star transform -/

namespace Langlands.KazhdanPatterson

open JacquetLanglands HarmonicAnalysis MeasureTheory Set Filter _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
open Hecke.TestFunction (characteristic)

attribute [local instance] trivialCoefficientAction

open private matrix_power_open from Langlands.Covering.KazhdanPatterson.KPRegularPowerBranches

/-- The corrected star sends neighborhoods to neighborhoods at regular powers. -/
theorem kpRegularStarOpen {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ} (hn : (n : F) ≠ 0)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) :
    let τ := κ.pointwiseMul (determinantTwist H c)
    ∀ D : LocalSplitData (projection τ),
    letI := D.topology
    ∀ x : GeneralLinear r F, IsRegularSemisimple (x ^ n) →
    map (kpTwistedStarMap hn κ H c) (𝓝 x) = 𝓝 (kpTwistedStarMap hn κ H c x) := by
  intro τ D
  let := D.topology
  intro x hx
  let S := kpTwistedStarMap hn κ H c
  have h := kpRegularStarContinuity hn κ H c D x hx
  refine le_antisymm h ?_
  obtain ⟨U, hU, hUx, hi⟩ := D.isLocalHomeomorph_projection.isLocallyInjective (S x)
  intro A hA
  have ha : S ⁻¹' (A ∩ U) ∈ 𝓝 x := inter_mem hA (h (hU.mem_nhds hUx))
  have hv : (· ^ n) '' (S ⁻¹' (A ∩ U)) ∈ 𝓝 (projection τ (S x)) := by
    let : NontriviallyNormedField F := LocalGalois.localNormedField F
    let : CompleteSpace F := LocalGalois.localNormedField_complete F
    rw [show projection τ (S x) = x ^ n from projection_kpTwistedStarMap hn κ H c x,
      ← matrix_power_open hn hx]
    exact image_mem_map ha
  refine mem_of_superset (inter_mem (hU.mem_nhds hUx) (D.continuous_projection.continuousAt hv)) ?_
  rintro y ⟨hy, z, hz, he⟩
  have he' : S z = y := hi hz.2 hy ((projection_kpTwistedStarMap hn κ H c z).trans he)
  exact he' ▸ (show S z ∈ A from hz.1)

/-- Where the root sum is nonzero, every neighborhood of the root gives a
compact open indicator in its star image whose pullback has nonzero value
under the linear distribution, whenever the pullback is Schwartz–Bruhat. -/
def KPRegularStarSupportStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {r n : ℕ} [Fintype (rootsOfUnity n F)] (hn : (n : F) ≠ 0)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    let τ := κ.pointwiseMul (determinantTwist H c)
    ∀ D : LocalSplitData (projection τ),
    letI := D.topology
    ∀ [MeasurableSpace (GeneralLinear r F)] [BorelSpace (GeneralLinear r F)]
      (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      (Θ : Distribution (GeneralLinear r F)) (b : GeneralLinear r F → ℂ)
      (x : GeneralLinear r F), IsRegularSemisimple (x ^ n) →
    (∀ t, t ^ n = x ^ n → HasLocalValue μ Θ t (b t)) →
    (∑ᶠ (t : GeneralLinear r F) (_ : t ^ n = x ^ n),
      (kpWeylDiscriminantFactor t : ℂ) * b t * (ε.val (kpTwistedStarLiftRatio hn κ H c x t) : ℂ)) ≠ 0 →
    ∀ W ∈ 𝓝 x, ∃ (J : Set τ.Extension) (hJ : IsClopen J) (hJc : IsCompact J),
      kpTwistedStarMap hn κ H c x ∈ J ∧ J ⊆ kpTwistedStarMap hn κ H c '' W ∧
      ∀ f : SchwartzBruhat (GeneralLinear r F),
        (∀ z, f z = kpStarPullback hn κ H c ε (characteristic hJ hJc) z) → Θ f ≠ 0

theorem kpRegularStarSupport : KPRegularStarSupportStatement := by
  intro F _ _ _ _ _ r n _ hn κ H c ε τ D
  let := D.topology
  have := D.isTopologicalGroup
  intro _ _ μ _ _ Θ b x hx hb hne W hW
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let s := kpTwistedStarMap hn κ H c x
  obtain ⟨U, hU, hUx, hinj⟩ := D.isLocalHomeomorph_projection.isLocallyInjective s
  have hp : projection τ s = x ^ n := projection_kpTwistedStarMap hn κ H c x
  have hw : kpTwistedStarMap hn κ H c '' W ∈ 𝓝 s := by
    rw [show s = kpTwistedStarMap hn κ H c x from rfl, ← kpRegularStarOpen hn κ H c D x hx]
    exact image_mem_map hW
  obtain ⟨A, hAc, hA, hAx, hAU⟩ := exists_isCompact_isClopen_subset
    (hU.inter isOpen_interior) (show s ∈ U ∩ interior (kpTwistedStarMap hn κ H c '' W) from
      ⟨hUx, mem_interior_iff_mem_nhds.mpr hw⟩)
  obtain ⟨V, hV, hv⟩ := kpRegularStarDistribution hn κ H c ε D μ Θ
    b x hx hb A hA hAc hAx (hinj.mono (hAU.trans inter_subset_left))
  obtain ⟨J, hJc, hJ, hJs, hsub⟩ := exists_isCompact_isClopen_subset
    (hA.isOpen.inter (isOpen_interior.preimage D.continuous_projection))
    (show s ∈ _ from ⟨hAx, show projection τ s ∈ interior V by rw [hp]; exact mem_interior_iff_mem_nhds.mpr hV⟩)
  have hJA := hsub.trans inter_subset_left
  have hJV : projection τ '' J ⊆ V := image_subset_iff.mpr
    (hsub.trans (inter_subset_right.trans (preimage_mono interior_subset)))
  refine ⟨J, hJ, hJc, hJs, (hJA.trans hAU).trans (inter_subset_right.trans interior_subset), ?_⟩
  intro f hf
  have h := hv J hJ.isOpen hJc hJA hJV f hf
  have hpos : 0 < μ.real (projection τ '' J) := ENNReal.toReal_pos
    ((D.isOpenMap_projection J hJ.isOpen).measure_ne_zero μ ⟨_, s, hJs, rfl⟩)
    (hJc.image D.continuous_projection).measure_lt_top.ne
  intro hz
  rw [hz, mul_zero] at h
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') hne h.symm

end Langlands.KazhdanPatterson
