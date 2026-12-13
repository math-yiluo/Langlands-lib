import Langlands.Covering.KazhdanPatterson.KPStarCharacterDeterminationReductionStatement
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.BaseChange.CharacterLocalValueConjugation
import Langlands.BaseChange.EllipticCharacterCentralProduct
import Langlands.BaseChange.RegularSetOpenConull
import Langlands.Representation.Character.SeparationProof

/-! # Character separation from good regular support and local integrability -/

namespace Langlands.KazhdanPatterson

open CategoryTheory MeasureTheory Filter
open NormalizedTwoCocycle.Extension (inl projection projection_surjective)
open JacquetLanglands (IsRegularSemisimple HasCharacterValue)
open BaseChange (hasCharacterValue_mul_left_of_scalar)

attribute [local instance] trivialCoefficientAction

/-- A nonzero genuine character value forces the cover element to be good. -/
theorem isGoodCoverElement_of_character_ne_zero {A B : Type*} [CommGroup A] [Group B]
    {σ : CentralTwoCocycle B A} [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension]
    [T2Space σ.Extension] [LocallyCompactSpace σ.Extension] [TotallyDisconnectedSpace σ.Extension]
    {ε : FaithfulCoefficientCharacter A} (V : GenuineSmoothRep (inl σ) ε)
    {hV : IsAdmissible V.obj.representation} {g : σ.Extension} {a : ℂ}
    (h : HasCharacterValue V.obj.representation hV g a) (ha : a ≠ 0) :
    IsGoodCoverElement (projection σ) g := by
  intro x hx
  let k : (projection σ).ker := ⟨x⁻¹ * g * x * g⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, mul_assoc _ (projection σ g),
      ← hx.eq, inv_mul_cancel_left, mul_inv_cancel]⟩
  have he : inl σ (σ.kernelCoefficient k) * g = x⁻¹ * g * x := by
    rw [σ.inl_kernelCoefficient]
    exact inv_mul_cancel_right _ _
  have hv := hasCharacterValue_mul_left_of_scalar h (V.property (σ.kernelCoefficient k))
  rw [he] at hv
  have hε := mul_right_cancel₀ ha ((hv.unique (h.conjugate x)).trans (one_mul a).symm)
  have hk : σ.kernelCoefficient k = 1 := ε.property (Units.ext (by rw [map_one]; exact hε))
  rw [hk, map_one, one_mul] at he
  exact eq_inv_mul_iff_mul_eq.mp (by rw [← mul_assoc]; exact he)

/-- Almost every element of a locally split finite cover projects to a regular element. -/
theorem ae_regularSemisimple_projection {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {r n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) :
    letI := D.topology
    letI : MeasurableSpace σ.Extension := borel _
    ∀ (μ : Measure σ.Extension) [μ.IsHaarMeasure], ∀ᵐ g ∂μ, IsRegularSemisimple (projection σ g) := by
  let := D.topology
  let := D.isTopologicalGroup
  let := LocalFieldTopology.generalLinear_t2Space F r
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let := D.locallyCompactSpace
  let : MeasurableSpace σ.Extension := borel _
  let : BorelSpace σ.Extension := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear r F) := borel _
  let : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  intro μ _
  have ht : Tendsto (projection σ) (cocompact _) (cocompact _) :=
    hasBasis_cocompact.tendsto_right_iff.mpr fun _ hC =>
      ((isProperMap_projection σ D hn).isCompact_preimage hC).compl_mem_cocompact
  have := Measure.isHaarMeasure_map μ (projection σ) D.continuous_projection
    (projection_surjective σ) ht
  exact ae_of_ae_map D.continuous_projection.measurable.aemeasurable
    (ae_iff.mpr ((BaseChange.regularSemisimpleOpenConull F r).2 (μ.map (projection σ))))

set_option maxHeartbeats 1200000 in
/-- Equality of star values with a common central character implies equivalence,
given good regular support and the local character theorem. -/
theorem kpStarCharacterDeterminationReduction : KPStarCharacterDeterminationReductionStatement := by
  intro support localChar F _ _ _ _ _ n _ hζ hn hA H hH r hr c hc ψ hψ K G D ε ω
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace G.Extension := borel _
  have : BorelSpace G.Extension := ⟨rfl⟩
  intro L L' ir ir' hω hω' hL hL' hstar
  have hchar := localChar F n hζ hn hA H hH r hr c hc ψ hψ D
  obtain ⟨Θ, hΘ, val, -⟩ := hchar L.obj L.obj.representation hL ir
  obtain ⟨Θ', hΘ', val', -⟩ := hchar L'.obj L'.obj.representation hL' ir'
  let μ : Measure G.Extension := Measure.haar
  have heq : Θ =ᵐ[μ] Θ' := by
    filter_upwards [ae_regularSemisimple_projection G D hn μ] with g hg
    by_cases hgood : IsGoodCoverElement (projection G) g
    · obtain ⟨z, x, hz, hx⟩ := support F n hζ hn hA H hH r hr c hc ψ hψ g hg hgood
      obtain ⟨a, ha, ha'⟩ := hstar x hx
      let s := kpTwistedStarMap hn K H c x
      have hs : projection G s = x ^ n := projection_kpTwistedStarMap hn K H c x
      have hm : g * s⁻¹ * z.val⁻¹ ∈ Subgroup.center G.Extension := by
        apply G.ker_projection_le_center
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_inv, hs, hz,
          mul_inv_cancel_right, mul_inv_cancel]
      let w : Subgroup.center G.Extension := ⟨g * s⁻¹, by
        simpa only [inv_mul_cancel_right] using (Subgroup.center G.Extension).mul_mem hm z.property⟩
      have hw : (Subgroup.center G.Extension).subtype w * s = g := inv_mul_cancel_right _ _
      have ht := hasCharacterValue_mul_left_of_scalar ha (hω w)
      have ht' := hasCharacterValue_mul_left_of_scalar ha' (hω' w)
      rw [show (Subgroup.center G.Extension).subtype w * kpTwistedStarMap hn K H c x = g from hw] at ht ht'
      exact ((val g hg).unique ht).trans (ht'.unique (val' g hg))
    · have hzero : Θ g = 0 := by
        by_contra h
        exact hgood (isGoodCoverElement_of_character_ne_zero L (val g hg) h)
      have hzero' : Θ' g = 0 := by
        by_contra h
        exact hgood (isGoodCoverElement_of_character_ne_zero L' (val' g hg) h)
      exact hzero.trans hzero'.symm
  have hd : Character.distribution μ L.obj.representation hL =
      Character.distribution μ L'.obj.representation hL' := by
    ext f
    rw [(hΘ μ).2 f, (hΘ' μ).2 f]
    exact integral_congr_ae (heq.mono fun g h => congrArg (fun t => f g * t) h)
  obtain ⟨e⟩ := CharacterSeparation.nonempty_equiv_of_distribution_eq μ hL hL' ir ir' hd
  exact ⟨ObjectProperty.isoMk _ (SmoothRep.mkIso e)⟩

end Langlands.KazhdanPatterson
