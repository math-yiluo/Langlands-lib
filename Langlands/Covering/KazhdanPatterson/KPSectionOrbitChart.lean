import Langlands.Covering.KazhdanPatterson.KPSectionStarDifference
import Langlands.Covering.KazhdanPatterson.KPTraceStarOrbits
import Langlands.BaseChange.RegularOrbitParameters

/-! # A chart separating central translates of a regular star orbit -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open _root_.Topology BaseChange JacquetLanglands QuotientIntegration Set
open NormalizedTwoCocycle.Extension (inl projection projection_inl inl_injective)
open scoped Classical
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
local notation "G" => GeneralLinear r F

/-- Along one orbit a neighborhood upstairs can be specified downstairs whenever
both elements are regular semisimple with the same centralizer. -/
theorem kpSectionOrbitNeighborhood {x t : G} (hx : IsRegularSemisimple x)
    (ht : IsRegularSemisimple t) (he : glCentralizer t = glCentralizer x)
    {A : Set G} (hA : A ∈ 𝓝 x) : ∃ W : Set G, IsOpen W ∧ t ∈ W ∧
      ∀ g : G, g⁻¹ * t * g ∈ W → g⁻¹ * x * g ∈ A := by
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_sigmaCompactSpace F r
  obtain ⟨U, hUA, hU, hxU⟩ := mem_nhds_iff.mp hA
  have aux (T : Subgroup G) (e : glCentralizer t = T) (B : Set (LeftQuotient T))
      (hB : IsOpen B) : ∃ W : Set G, IsOpen W ∧
        ∀ g : G, g⁻¹ * t * g ∈ W ↔ leftQuotientMap T g ∈ B := by
    subst T
    have hi := IsInducing.subtypeVal.comp (regularSemisimpleOrbitHomeomorph t ht).isInducing
    obtain ⟨W, hW, rfl⟩ := hi.isOpen_iff.mp hB
    exact ⟨W, hW, fun _ => Iff.rfl⟩
  obtain ⟨W, hW, hw⟩ := aux _ he _
    (hU.preimage (continuous_subtype_val.comp (regularSemisimpleOrbitHomeomorph x hx).continuous))
  have h (g : G) : g⁻¹ * t * g ∈ W ↔ g⁻¹ * x * g ∈ U := hw g
  exact ⟨W, hW, by simpa using (h 1).mpr (by simpa using hxU), fun g hg => hUA ((h g).mp hg)⟩

variable [CharZero F] (hn : (n : F) ≠ 0)
  (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c))))
local notation "σ" => κ.pointwiseMul (determinantTwist H c)
local notation "S" => kpTwistedStarMap hn κ H c

/-- A compact clopen neighborhood of the star meeting only the unshifted
copy of its conjugacy orbit, with regular projected support. -/
structure KPSectionOrbitChart (x : G) (B : Set (σ).Extension) : Prop where
  clopen : letI := D.topology; IsClopen B
  compact : letI := D.topology; IsCompact B
  contains : S x ∈ B
  regular : ∀ y ∈ B, IsRegularSemisimple (projection σ y)
  separates : ∀ (a : rootsOfUnity n F) (g : G), inl σ a * S (g⁻¹ * x * g) ∈ B → a = 1

/-- Choose the chart inside a prescribed open neighborhood of the star. -/
theorem exists_kpSectionOrbitChart {x : G} (hx : IsRegularSemisimple (x ^ n))
    {V : Set (σ).Extension} (hV : letI := D.topology; V ∈ 𝓝 (S x)) :
    ∃ B ⊆ V, KPSectionOrbitChart hn κ H c D x B := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  obtain ⟨U, hU, hUx, hinj⟩ := D.isLocalHomeomorph_projection.isLocallyInjective (S x)
  have hc := kpRegularStarContinuity hn κ H c D x hx
  obtain ⟨W, hW, hWx, hw⟩ := kpSectionOrbitNeighborhood (kpRegular_of_regular_pow hx) hx
    (glCentralizer_pow_of_regular hx) (hc (hU.mem_nhds hUx))
  have hp (y : G) : projection σ (S y) = y ^ n := projection_kpTwistedStarMap hn κ H c y
  have hO := (hW.inter (isOpen_regularSemisimple (F := F) r)).preimage D.continuous_projection
  have hm : projection σ (S x) ∈ W ∩ {y : G | IsRegularSemisimple y} := by
    rw [hp]; exact ⟨hWx, hx⟩
  obtain ⟨B, hk, hb, hs, hsub⟩ := exists_isCompact_isClopen_subset
    (isOpen_interior.inter (hU.inter hO)) (show S x ∈ _ from ⟨mem_interior_iff_mem_nhds.mpr hV, hUx, hm⟩)
  refine ⟨B, fun y hy => interior_subset (hsub hy).1, hb, hk, hs,
    fun y hy => (hsub hy).2.2.2, ?_⟩
  intro a g ha
  have hq : projection σ (inl σ a * S (g⁻¹ * x * g)) = projection σ (S (g⁻¹ * x * g)) := by
    rw [map_mul, projection_inl, one_mul]
  have ht : projection σ (inl σ a * S (g⁻¹ * x * g)) ∈ W := (hsub ha).2.2.1
  rw [hq, hp, show (g⁻¹ * x * g) ^ n = g⁻¹ * x ^ n * g by
    simpa only [inv_inv] using conj_pow (a := g⁻¹) (b := x) (i := n)] at ht
  have hy : S (g⁻¹ * x * g) ∈ U := hw g ht
  have he := hinj (hsub ha).2.1 hy hq
  apply inl_injective σ
  rw [map_one]
  exact mul_right_cancel (he.trans (one_mul _).symm)

end Langlands.KazhdanPatterson
