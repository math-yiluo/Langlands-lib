import Langlands.Representation.Archimedean.FiniteIndexUnitaryRestrictionProof
import Langlands.Representation.RealReductive.Bridge.SimilitudeIdentityComponent
import Langlands.Representation.RealReductive.CompactCartanIdentityComponentProof
import Langlands.Representation.RealReductive.CompactCentreTemperedProof
import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterStatement
import Langlands.Representation.RealReductive.DiscreteSeriesHilbertCoefficientsProof
import Langlands.Representation.RealReductive.ZeroGroupHaar
import Langlands.Representation.RealReductive.ZeroGroupIdentityComponentCompactCentreProof
import Langlands.Representation.RealReductive.ZeroGroupRestriction
import Langlands.Representation.RealReductive.ZeroReductiveInnerType

/-! # A discrete-series constituent on the identity component -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace Langlands.RealReductive

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "H" => Subgroup.connectedComponentOfOne R.zeroGroup

private theorem characterLog_eq_zero_of_mem_compact_center
    {L : Type*} [Group L] [TopologicalSpace L] (hc : IsCompact (Subgroup.center L : Set L))
    (χ : L →* ℝˣ) (hχ : Continuous χ) {z : L} (hz : z ∈ Subgroup.center L) :
    characterLog χ z = 0 := by
  obtain ⟨k, hk, hmax⟩ := hc.exists_isMaxOn ⟨1, (Subgroup.center L).one_mem⟩
    (continuous_characterLog χ hχ).continuousOn
  have hkk := hmax ((Subgroup.center L).mul_mem hk hk)
  have hz' := hmax hz
  have hzinv := hmax ((Subgroup.center L).inv_mem hz)
  change characterLog χ (k * k) ≤ characterLog χ k at hkk
  change characterLog χ z ≤ characterLog χ k at hz'
  change characterLog χ z⁻¹ ≤ characterLog χ k at hzinv
  rw [characterLog_mul] at hkk
  rw [characterLog_inv] at hzinv
  linarith

/-- The identity component of `⁰G` is its own norm-one subgroup. -/
theorem zeroGroup_identityComponent_zeroReductive (hI : R.IsInnerType) :
    (R.zeroReductive hI).identityComponent.zeroGroup = ⊤ := by
  let S := (R.zeroReductive hI).identityComponent
  have hS : S.IsInnerType :=
    Bridge.isInnerType_identityComponent _ (R.zeroReductive_isInnerType hI)
  have hc : IsCompact (Subgroup.center H : Set H) :=
    zeroGroupIdentityComponentCompactCentre R hI
  refine eq_top_iff.mpr fun g _ => S.mem_zeroGroup_iff_abs.mpr fun χ hχ => ?_
  apply (characterLog_eq_zero_iff χ g).mp
  let m := S.zeroProjection hS g
  let a := S.splitProjection hS g
  have hm : characterLog χ (m : H) = 0 :=
    (characterLog_eq_zero_iff χ (m : H)).mpr (S.mem_zeroGroup_iff_abs.mp m.2 χ hχ)
  have ha : characterLog χ (a : H) = 0 :=
    characterLog_eq_zero_of_mem_compact_center hc χ hχ (S.splitComponent_le_center hS a.2)
  rw [← S.zeroProjection_mul_splitProjection hS g, characterLog_mul, hm, ha, add_zero]

/-- The Haar measure on the identity component obtained by restricting the measure on `⁰G`. -/
def zeroGroupIdentityComponentMeasure (μ : Measure R.zeroGroup) : Measure H :=
  μ.comap (Subgroup.subtype H)

theorem isHaarMeasure_zeroGroupIdentityComponentMeasure (hI : R.IsInnerType)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    (R.zeroGroupIdentityComponentMeasure μ).IsHaarMeasure := by
  let := R.secondCountableTopology_zeroGroup
  exact Measure.IsHaarMeasure.comap (f := Subgroup.subtype H) (mH := inferInstance) μ
    (R.zeroReductive hI).isOpen_connectedComponentOfOne.isOpenEmbedding_subtypeVal

/-- A discrete series modulo the split component contains an irreducible discrete series
on the identity component of `⁰G`, for the measure pulled back from `⁰G`. -/
theorem exists_discreteSeries_on_zeroGroupIdentityComponent (hI : R.IsInnerType)
    {δ : HilbertRepresentation.{v, w} G} {χ : R.splitComponent →* ℂˣ}
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] (hd : R.IsDiscreteSeriesModuloSplit μ χ δ) :
    ∃ (C : Submodule ℂ δ.Space) (hC : IsClosed (C : Set δ.Space))
      (hst : ∀ g ∈ H, ∀ x ∈ C, (δ.restrict R.zeroGroup).action g x ∈ C),
      let S := (R.zeroReductive hI).identityComponent
      let σ := (δ.restrict R.zeroGroup).subrepresentation H C hC hst
      let ν := (R.zeroGroupIdentityComponentMeasure μ).comap S.zeroGroup.subtype
      σ.IsIrreducible ∧ σ.IsUnitary ∧ ν.IsHaarMeasure ∧ IsDiscreteSeries S σ ν := by
  let R₀ := R.zeroReductive hI
  let S := R₀.identityComponent
  let δ₀ := δ.restrict R.zeroGroup
  let ν₀ : Measure R₀.zeroGroup := μ.comap (Subtype.val : R₀.zeroGroup → R.zeroGroup)
  have hμ₀ : ν₀.map Subtype.val = μ := by
    change (μ.comap (Subtype.val : R₀.zeroGroup → R.zeroGroup)).map Subtype.val = μ
    rw [(R.measurableEmbedding_zeroGroup_val hI).map_comap, Subtype.range_coe,
      R.zeroGroup_zeroReductive hI, Subgroup.coe_top, Measure.restrict_univ]
  obtain ⟨hirr, hdisc, -, hsplit⟩ := hd
  have hirr₀ : δ₀.IsIrreducible :=
    (R.isIrreducible_iff_restrict hI χ δ
      (by simpa only [Units.val_inv_eq_inv_val] using hsplit)).mp hirr
  have hdisc₀ : IsDiscreteSeries R₀ δ₀ ν₀ := by
    refine ⟨(R.isUnitaryOnZeroGroup_restrict_iff hI δ).mpr hdisc.1, ?_⟩
    apply (R.hasLpCoefficients_restrict_iff hI δ ν₀ 2).mpr
    rw [hμ₀]
    exact hdisc.2
  obtain ⟨hunit₀, hall⟩ :=
    ((discreteSeriesHilbertCoefficients R₀) (inferInstance : BorelSpace R.zeroGroup)
      (R.zeroGroup_zeroReductive hI) μ inferInstance δ₀ hirr₀).mp hdisc₀
  let : Finite (R.zeroGroup ⧸ H) := (compactCartanIdentityComponent R₀).2.2.1
  obtain ⟨C, hC, hstab, hirrC⟩ :=
    Langlands.Archimedean.finiteIndexUnitaryRestriction H δ₀.action hunit₀ hirr₀
  let hst (g : R.zeroGroup) (hg : g ∈ H) (x : δ.Space) (hx : x ∈ C) : δ₀.action g x ∈ C :=
    hstab ⟨g, hg⟩ ⟨x, hx⟩
  let σ := δ₀.subrepresentation H C hC hst
  have hirrσ : σ.IsIrreducible := hirrC
  have hunitσ : σ.IsUnitary := by
    intro g x y
    change ⟪δ₀.action g.val (x : C).val, δ₀.action g.val (y : C).val⟫_ℂ =
      ⟪(x : C).val, (y : C).val⟫_ℂ
    exact hunit₀ g.val (x : C).val (y : C).val
  let μH := R.zeroGroupIdentityComponentMeasure μ
  let : μH.IsHaarMeasure := R.isHaarMeasure_zeroGroupIdentityComponentMeasure hI μ
  have hH := R₀.isOpen_connectedComponentOfOne
  have hcoeff (x y : C) : MemLp (fun g : H => ⟪x, σ.action g y⟫_ℂ) 2 μH := by
    have hmap : μH.map Subtype.val = μ.restrict (H : Set R.zeroGroup) := by
      exact map_comap_subtype_coe hH.measurableSet μ
    have hm : MemLp (fun g : R.zeroGroup => ⟪x.val, δ₀.action g y.val⟫_ℂ) 2
        (μH.map (Subtype.val : H → R.zeroGroup)) := by
      rw [hmap]
      exact (hall x.val y.val).restrict (H : Set R.zeroGroup)
    exact (MeasurableEmbedding.subtype_coe hH.measurableSet).memLp_map_measure_iff.mp hm
  have htop := R.zeroGroup_identityComponent_zeroReductive hI
  have hopen : IsOpen (S.zeroGroup : Set H) := by
    rw [htop, Subgroup.coe_top]
    exact isOpen_univ
  let ν := μH.comap S.zeroGroup.subtype
  have hν : ν.IsHaarMeasure := by
    let := R.secondCountableTopology_zeroGroup
    exact Measure.IsHaarMeasure.comap (f := S.zeroGroup.subtype) (mH := inferInstance) μH
      hopen.isOpenEmbedding_subtypeVal
  exact ⟨C, hC, hst, hirrσ, hunitσ, hν,
    ((discreteSeriesHilbertCoefficients S) (inferInstance : BorelSpace H)
      htop μH inferInstance σ hirrσ).mpr ⟨hunitσ, hcoeff⟩⟩

end Langlands.RealReductive.RealReductiveGroup
