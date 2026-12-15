import Langlands.Representation.RealReductive.GrothendieckTraceExpansionStatement
import Langlands.Representation.RealReductive.IrreducibleTraceClassProof
import Langlands.Representation.RealReductive.BasicImaginaryTemperedReductionProof
import Langlands.Representation.RealReductive.TraceAdditivityProof
import Langlands.Representation.RealReductive.SplitAverageTraceProof
import Langlands.Representation.RealReductive.ZeroReductiveProjection
import Langlands.Representation.RealReductive.IrreducibleAdmissibleCharactersProof

/-! # A common trace identity on ordinary and covariant tests -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean MeasureTheory GKModule TraceAdditivity

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The additive trace on classes evaluates on any equivalent admissible realization
with a linear bound on compact-type multiplicities. -/
theorem exists_traceHom_of_isOfHilbertRepresentation (hR : R.IsInnerType)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]
    (μ : Measure (⊤ : Subgroup G)) (hμ : μ.IsHaarMeasure) (f : GlobalTestFunction R) :
    ∃ Θ : grothendieckGroup.{u, v, w} R →+ ℂ,
      ∀ (V : HilbertRepresentation.{v, w} G) (X : FiniteLengthHarishChandraModule.{u, v, w} R),
        X.val.IsOfHilbertRepresentation V → IsAdmissibleLC V.action R.maximalCompact →
        (∃ C, HasKTypeMultiplicityBound R V C) →
        HasTraceOn V.action ⊤ μ f (Θ (grothendieckGroup.ofObject R X)) := by
  obtain ⟨Θ, hΘ⟩ := exists_addMonoidHom_factorSum (hcTrace.{u, v, w} R μ f) (hcTrace_congr hR)
  refine ⟨Θ, ?_⟩
  rintro V X ⟨ρ, dπ, h, e, he⟩ hadm ⟨C, hC⟩
  obtain ⟨c, hc⟩ := exists_hasTraceOn_top R hR V C hadm hC μ hμ f f.property
  obtain ⟨s, hs, ht⟩ := gkCompositionSeries X.val.compactAction X.val.lieAction
    X.2.2.1 X.2.2.2 ⊥ ⊤ bot_le
  let t := seriesMap e.toLinearMap he e.injective s
  have hh : t.head = ⊥ := by
    change stableMap e.toLinearMap he s.head = ⊥
    rw [hs]
    exact Subtype.ext (Submodule.map_bot _)
  have hl : t.last = ⊤ := by
    change stableMap e.toLinearMap he s.last = ⊤
    rw [ht]
    refine Subtype.ext ?_
    change (⊤ : Submodule ℂ X.val.Space).map e.toLinearMap = ⊤
    rw [Submodule.map_top, LinearMap.range_eq_top]
    exact e.surjective
  rw [hΘ X s hs ht, ← factorSum_seriesMap _ (hcTrace_congr hR) e.toLinearMap he e.injective s,
    factorSum_hcTrace hR t.length V hadm ρ dπ h t rfl hh hl c hc]
  exact hc

/-- The split component is the closed kernel of the projection to the zero group. -/
private theorem closed_split_of_inner (hR : R.IsInnerType) : IsClosed (R.splitComponent : Set G) := by
  have := R.t2Space
  have he : (R.splitComponent : Set G) = {g | R.zeroProjection hR g = 1} := by
    ext g
    refine ⟨fun hg => R.zeroProjection_splitComponent hR ⟨g, hg⟩, fun hg => ?_⟩
    change R.zeroProjection hR g = 1 at hg
    have h := R.zeroProjection_mul_splitProjection hR g
    rw [hg, Subgroup.coe_one, one_mul] at h
    exact h ▸ (R.splitProjection hR g).property
  rw [he]
  exact isClosed_eq (R.continuous_zeroProjection hR) continuous_const

/-- The same additive description applies to a covariant test, on the specified split block. -/
theorem exists_sliceTraceHom_of_isOfHilbertRepresentation (hR : R.IsInnerType)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (χ : R.splitComponent →* ℂˣ) (hχ : Continuous χ)
    (μ : Measure R.zeroGroup) (hμ : μ.IsHaarMeasure) (f : TestFunction R χ) :
    ∃ Θ : grothendieckGroup.{u, v, w} R →+ ℂ,
      ∀ (V : HilbertRepresentation.{v, w} G) (X : FiniteLengthHarishChandraModule.{u, v, w} R),
        X.val.IsOfHilbertRepresentation V → IsAdmissibleLC V.action R.maximalCompact →
        (∃ C, HasKTypeMultiplicityBound R V C) → HasSplitCharacter R V χ⁻¹ →
        HasTraceOn V.action R.zeroGroup μ f (Θ (grothendieckGroup.ofObject R X)) := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have := R.locallyCompactSpace
  have : LocallyCompactSpace R.splitComponent := (closed_split_of_inner R hR).locallyCompactSpace
  let μA : Measure R.splitComponent := Measure.haar
  let μG := splitProductMeasure μ μA
  obtain ⟨hG, havg, -⟩ := splitAverageTrace.{u, v, w} 𝔸 G R hR μ μA
  obtain ⟨-, hsurj, heq⟩ := havg χ hχ
  obtain ⟨F, hF⟩ := hsurj f
  have hopen : IsOpen ((⊤ : Subgroup G) : Set G) := by simp
  have htop : (μG.comap (Subtype.val : (⊤ : Subgroup G) → G)).IsHaarMeasure :=
    Measure.IsHaarMeasure.comap (f := (⊤ : Subgroup G).subtype) (mH := inferInstance)
      μG hopen.isOpenEmbedding_subtypeVal
  obtain ⟨Θ, hΘ⟩ := exists_traceHom_of_isOfHilbertRepresentation.{u, v, w} R hR _ htop F
  refine ⟨Θ, fun V X hX hadm hC hsplit => ?_⟩
  rw [← hF]
  exact (heq V hsplit F _).mp (hΘ V X hX hadm hC)

/-- An integral relation in the Grothendieck group gives the ordinary and covariant
trace identities with the same coefficients. -/
theorem grothendieckTraceExpansion [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] :
    GrothendieckTraceExpansionStatement.{u, v, w} R := by
  intro hR χ ωZ π hirr hadm hω hχ n a πj X Y hX hY hrel HasExpansionOn
  have hC : ∃ C, HasKTypeMultiplicityBound R π C := by
    let : MeasurableSpace G := borel G
    have : BorelSpace G := ⟨rfl⟩
    exact ⟨1, (irreducibleTraceClass 𝔸 G R π hR hirr hadm).1⟩
  have eval (Θ : grothendieckGroup.{u, v, max v w} R →+ ℂ) :
      Θ (grothendieckGroup.ofObject R X) = ∑ j, a j • Θ (grothendieckGroup.ofObject R (Y j)) := by
    rw [hrel, map_sum]
    exact Finset.sum_congr rfl fun j _ => map_zsmul Θ (a j) _
  constructor
  · intro μ hμ f hf hfc
    obtain ⟨Θ, hΘ⟩ := exists_traceHom_of_isOfHilbertRepresentation.{u, v, max v w}
      R hR μ hμ ⟨f, hf, hfc⟩
    exact ⟨_, _, hΘ π X hX hadm hC,
      fun j => hΘ (πj j) (Y j) (hY j).1 (hY j).2.1 (hY j).2.2.1, eval Θ⟩
  · intro μ hμ f
    let i := Subgroup.inclusion (R.splitComponent_le_center hR)
    have hsplit (V : HilbertRepresentation.{v, max v w} G)
        (hV : HasCentralCharacter R (linearRepresentation V.action) ωZ) :
        HasSplitCharacter R V χ⁻¹ := by
      intro b x
      have hb := hV (i b) x
      rw [hχ (i b) b.property] at hb
      exact hb
    have hc : Continuous χ := by
      obtain ⟨ω, hcont, hact⟩ := (irreducibleAdmissibleCharacters 𝔸 G R π.toFrechet hirr hadm).1
      have : Nontrivial π.Space := hirr.1
      obtain ⟨x, hx⟩ := exists_ne (0 : π.Space)
      have hi : Continuous i := continuous_subtype_val.subtype_mk _
      refine (hcont.comp hi).inv.congr fun b => ?_
      change (ω (i b))⁻¹ = χ b
      have he : ω (i b) = ωZ (i b) :=
        Units.ext (smul_left_injective ℂ hx ((hact (i b) x).symm.trans (hω (i b) x)))
      rw [he, hχ (i b) b.property, inv_inv]
      rfl
    obtain ⟨Θ, hΘ⟩ := exists_sliceTraceHom_of_isOfHilbertRepresentation.{u, v, max v w}
      R hR χ hc μ hμ f
    exact ⟨_, _, hΘ π X hX hadm hC (hsplit π hω),
      fun j => hΘ (πj j) (Y j) (hY j).1 (hY j).2.1 (hY j).2.2.1
        (hsplit (πj j) (hY j).2.2.2), eval Θ⟩

end Langlands.RealReductive
