import Langlands.Representation.NormalizedIntertwining.UnnormalizedRegionContinuation
import Langlands.Representation.NormalizedIntertwining.TemperedRegion

/-!
# Unnormalized presentations regular in the strict tempered range

For irreducible admissible tempered blocks and `Re(s_k - s_l) > 0` on the inversions of `σ`, the
unnormalized intertwining operator has a rational presentation that is regular at `s`, with value
the convergent intertwining integral. The tempered decay regions give full convergence and local
domination, and the region-generic continuation gives the presentation. See the paired Markdown.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology Filter
open scoped NNReal ENNReal CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry

namespace Langlands.NormalizedIntertwining.TemperedStrict

open GeneralLinear Geometric Aubert.General Jacquet
open Langlands.Plancherel Langlands.Plancherel.StandardIntertwining Langlands.GroupScheme
open Langlands.Plancherel.UnramifiedOperatorFamily
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GeneralLinear.PositiveSpherical
open Langlands.NormalizedIntertwining.Unnormalized

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
local instance tpFieldTopology : TopologicalSpace F.Carrier := (T).topology
local instance tpFieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
local instance tpFieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
local instance tpFieldTopologicalRing : IsTopologicalRing F.Carrier := isTopologicalRing T
local instance tpFieldT2 : T2Space F.Carrier := (T).fieldT2
local instance tpGLLocallyCompact (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  (T).generalLinearLocallyCompactSpace n
local instance tpGLNonarchimedean (n : ℕ) : NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  (T).generalLinearNonarchimedean n

variable {m : ℕ} (B : BlockShape (m + 1)) (σ : Equiv.Perm (Fin B.length))
  (π : Blocks.{uF, uV} F.canonicalTopologicalData B)

local instance tpLeviAffineHom : IsAffineHom (leviScheme F B).X.hom :=
  (leviScheme_isConnectedReductive F B).isAffineHom
local instance tpLeviAffine : IsAffine (leviScheme F B).X.left :=
  isAffine_of_isAffineHom (leviScheme F B).X.hom
local instance tpLeviLocallyOfFiniteType : LocallyOfFiniteType (leviScheme F B).X.hom := by
  have := (leviScheme_isConnectedReductive F B).smooth
  infer_instance

local instance tpQuotientMeasurable :
    MeasurableSpace (QuotientSpace (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) :=
  borel _
local instance tpQuotientBorel :
    BorelSpace (QuotientSpace (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := ⟨rfl⟩

variable [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] (μF : Measure F.Carrier)
  [μF.IsAddHaarMeasure]
  (htemp : ∀ i, F.canonicalTopologicalData.IsTempered (π i).representation)
  {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 2) {c : ℝ≥0ˣ} (hc : 1 < ((c : ℝ≥0) : ℝ))

include htemp ht ht' hc in
/-- **Convergence on the tempered decay regions.** For tempered blocks, `0 < t ≤ 1/2` and a slack
`c > 1`, every twist of `π_1 ⊗ ⋯ ⊗ π_m` by a character of `temperedRegion F t B σ c` has full
scalar domain for the inversion measure. -/
theorem scalarDomain_twist_eq_top_tempered {χ : unramifiedCharacters (leviNorms F B)}
    (hχ : χ ∈ temperedRegion F t B σ c) :
    StandardIntertwining.scalarDomain B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier) (targetRadical F B σ)
      ((embeddedInducing T B π 0).twist χ.val.toMonoidHom
        (unramifiedCharacter_isOpen_ker (leviNorms F B) χ))
      (inversionMeasure T B μF σ) = ⊤ :=
  scalarDomain_twist_eq_top_of_quotientDecay (h := B.generalSemidirectDecomposition)
    (hU := B.isClosed_unipotentSubgroup F.Carrier) (K := compactOpen F (m + 1))
    (ν := leviNorms F B) (U' := targetRadical F B σ) (hK := isCompact_compactOpen F (m + 1))
    (hPK := exists_parabolic_mul_compactOpen F B) (A := embeddedInducing T B π 0)
    (qν := inversionMeasure T B μF σ)
    (ξ := leviMajorant F (ord_uniformizerUnit F) t B)
    (hξ := leviMajorant_nonneg F (ord_uniformizerUnit F) t B)
    (hcoeff := exists_coefficient_le_leviMajorant F (ord_uniformizerUnit F) B π htemp ht ht')
    (σ := decayRep F B σ) (hσ := decayRep_spec F B σ)
    (W := temperedMajorant F t B σ c χ)
    (hW := integrable_temperedMajorant F t B σ μF c hχ)
    (hdecay := isLocallyUniformQuotientDecayOn_tempered F t B σ c hc χ)
    (χ := χ) (hχ := rfl)

include htemp ht ht' hc in
/-- **Local domination on the tempered decay regions.** For tempered blocks, `0 < t ≤ 1/2` and a
slack `c > 1`, the compact-picture integrands are locally dominated on
`temperedRegion F t B σ c`. -/
theorem compactIntegralLocallyDominatedOn_tempered :
    CompactIntegralLocallyDominatedOn B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier) (sourceRadical_isUnimodular F B)
      (compactOpen F (m + 1)) (B.isClosed_parabolic F.Carrier)
      (isCompact_compactOpen F (m + 1)) (exists_parabolic_mul_compactOpen F B)
      (leviNorms F B) (continuous_leviNorms F B) (continuous_sourceProjection F B)
      (embeddedInducing T B π 0)
      (targetRadical F B σ) (inversionMeasure T B μF σ) (temperedRegion F t B σ c) := by
  intro f k ℓ χ₀
  obtain ⟨N₀, hN₀, C, hC⟩ := isLocallyUniformQuotientDecayOn_tempered F t B σ c hc χ₀.val
    χ₀.val rfl
  have hdec : IsLocallyUniformQuotientDecayOn B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier) (compactOpen F (m + 1)) (leviNorms F B)
      (targetRadical F B σ) (decayRep F B σ) (leviMajorant F (ord_uniformizerUnit F) t B)
      (temperedMajorant F t B σ c χ₀.val) (interior N₀) := fun χ₁ hχ₁ =>
    ⟨interior N₀, isOpen_interior.mem_nhds hχ₁, C, fun χ hχ => hC χ (interior_subset hχ)⟩
  have hdom := compactIntegralLocallyDominatedOn_of_quotientDecay
    (h := B.generalSemidirectDecomposition) (hU := B.isClosed_unipotentSubgroup F.Carrier)
    (K := compactOpen F (m + 1)) (ν := leviNorms F B) (U' := targetRadical F B σ)
    (hδ := sourceRadical_isUnimodular F B) (hP := B.isClosed_parabolic F.Carrier)
    (hK := isCompact_compactOpen F (m + 1)) (hPK := exists_parabolic_mul_compactOpen F B)
    (hν := continuous_leviNorms F B) (hr := continuous_sourceProjection F B)
    (A := embeddedInducing T B π 0)
    (qν := inversionMeasure T B μF σ)
    (ξ := leviMajorant F (ord_uniformizerUnit F) t B)
    (hξ := leviMajorant_nonneg F (ord_uniformizerUnit F) t B)
    (hcoeff := exists_coefficient_le_leviMajorant F (ord_uniformizerUnit F) B π htemp ht ht')
    (σ := decayRep F B σ) (hσ := decayRep_spec F B σ)
    (W := temperedMajorant F t B σ c χ₀.val)
    (hW := integrable_temperedMajorant F t B σ μF c χ₀.2) (hdecay := hdec)
  have hmem : χ₀.val ∈ interior N₀ := mem_interior_iff_mem_nhds.mpr hN₀
  obtain ⟨bound, hint, hev⟩ := hdom f k ℓ ⟨χ₀.val, hmem⟩
  refine ⟨bound, hint, ?_⟩
  rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hev
  have h1 : ∀ᶠ y in 𝓝 χ₀.val, ∀ᵐ q ∂(inversionMeasure T B μF σ),
      ‖ℓ.val (unramifiedCompactIntegrand B.generalSemidirectDecomposition
        (B.isClosed_unipotentSubgroup F.Carrier) (sourceRadical_isUnimodular F B)
        (compactOpen F (m + 1)) (B.isClosed_parabolic F.Carrier)
        (isCompact_compactOpen F (m + 1)) (exists_parabolic_mul_compactOpen F B)
        (leviNorms F B) (continuous_leviNorms F B) (continuous_sourceProjection F B)
      (embeddedInducing T B π 0)
        (targetRadical F B σ) f k y q)‖ ≤ bound q := by
    filter_upwards [hev, isOpen_interior.mem_nhds hmem] with y hy hyN
    exact hy ⟨y, hyN⟩ rfl
  exact (continuous_subtype_val.tendsto χ₀).eventually h1

omit [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] [μF.IsAddHaarMeasure] in
/-- **Unnormalized presentations in the strict tempered range.** For irreducible admissible
tempered blocks and `Re(s_k - s_l) > 0` on the inversions of `σ`, there is a rational presentation
of the unnormalized operator `M(σ, π, ·)` for `μF` that is regular at `s` and whose value at `s`
is the convergent intertwining integral. -/
theorem exists_unnormalizedPresentation_tempered [MeasurableSpace F.Carrier]
    [BorelSpace F.Carrier] (μF : Measure F.Carrier) [μF.IsAddHaarMeasure]
    (hπ : ∀ i, Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (s : Fin B.length → ℂ)
    (hs : ∀ kl ∈ permutationInversions B.length σ, 0 < (s kl.1 - s kl.2).re) :
    ∃ P : RationalFamily («T» := T) (B := B) (B' := permutedShape B σ) («ι» := Fin B.length)
      π (permutedBlocks («T» := T) (B := B) σ π) id (permutedParameter σ),
      IsUnnormalizedPresentation («T» := T) (B := B) μF σ π P ∧ P.IsRegularAt s ∧
        IsIntertwiningIntegral μF σ π s (P.value s) := by
  obtain ⟨t, ht, ht', hst⟩ := exists_mem_temperedRegion F B σ s hs
  have hc := one_lt_slackUnit F ht
  have htemp : ∀ i, F.canonicalTopologicalData.IsTempered (π i).representation :=
    fun i => (hπ i).2.2
  obtain ⟨P, hP⟩ := exists_presentation_of_region F B σ π μF (fun i => ⟨(hπ i).1, (hπ i).2.1⟩)
    (temperedRegion F t B σ (slackUnit F t)) (isOpen_temperedRegion F t B σ _) ⟨s, hst⟩
    (fun χ hχ => scalarDomain_twist_eq_top_tempered F B σ π μF htemp ht ht' hc hχ)
    (compactIntegralLocallyDominatedOn_tempered F B σ π μF htemp ht ht' hc)
  obtain ⟨c, hc'⟩ := exists_forall_mem_temperedRegion F B σ t
  exact ⟨P, ⟨c, fun s' hs' => hP s' (hc' s' hs')⟩, hP s hst⟩

end Langlands.NormalizedIntertwining.TemperedStrict
