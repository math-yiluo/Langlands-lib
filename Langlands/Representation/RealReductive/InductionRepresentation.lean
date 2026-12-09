import Langlands.Representation.RealReductive.InductionBound
import Langlands.Representation.Archimedean.SmoothVectors
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The normalized induced representation on its Hilbert space

For a parabolic pair `P` of a linear real reductive group `R : RealReductiveGroup 𝔸 G`, a Hilbert
representation `σ` of `M = P.zeroLeviSubgroup` and `ν : P.ComplexDual`, this module extends the
left translations `(g F)(x) = F(g⁻¹ x)` of the smooth vectors (`normalizedInductionTranslation`)
to the Hilbert space `normalizedInductionSpace P σ ν`, the closure in `L²(K, σ.Space)` of their
restrictions to `K` (Knapp 1986, Ch. VII, §1, printed p. 168):

* `normalizedInductionRep P σ ν : G →* (normalizedInductionSpace P σ ν →L[ℂ] _)`, with
  `normalizedInductionRep_embed`: it agrees with the left translations on the smooth vectors;
* `exists_opNorm_normalizedInductionRep_le`: its operator norms are bounded on compact sets;
* `isContinuousRepresentation_normalizedInductionRep`: it is jointly continuous;
* `exists_normalizedInductionRep`: the second conjunct of `NormalizedInductionStatement` for
  fixed `R`, `P`, `σ` and `ν`.

The extension uses the translation bound `exists_norm_restrict_translation_le` of the module
`InductionBound`; joint continuity follows from the local bound and the continuity of
`g ↦ g F` for smooth `F` by the general `continuous_apply_of_denseRange`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Topology Filter

universe u v w

namespace Langlands.RealReductive

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

/-- A linear real reductive group is locally compact. -/
theorem locallyCompactSpace (R : RealReductiveGroup 𝔸 G) : LocallyCompactSpace G := by
  let : NormedRing 𝔸 := moduleNormedRing 𝔸
  let : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
  let : ChartedSpace R.lieAlgebra G := R.expChartedSpace
  exact ChartedSpace.locallyCompactSpace R.lieAlgebra G

end RealReductiveGroup

/-- A family of bounded operators `π x` on a normed space, locally bounded in `x` and with
`x ↦ π x (e v)` continuous for every `v`, where `e` has dense range, is jointly continuous. -/
theorem continuous_apply_of_denseRange {X E V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (π : X → E →L[ℂ] E) {e : V → E}
    (he : DenseRange e) (hb : ∀ x, ∃ S ∈ 𝓝 x, ∃ C, 0 ≤ C ∧ ∀ y ∈ S, ‖π y‖ ≤ C)
    (hc : ∀ v, Continuous fun x => π x (e v)) :
    Continuous fun p : X × E => π p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨S, hS0, C, hC, hCS⟩ := hb p.1
  have hCp : ‖π p.1‖ ≤ C := hCS _ (mem_of_mem_nhds hS0)
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (4 * (C + 1))
  have hδ : 0 < δ := by
    dsimp only [δ]
    positivity
  have hC1δ : (C + 1) * δ = ε / 4 := by
    have hC1 : C + 1 ≠ 0 := by positivity
    dsimp only [δ]
    field_simp
  have hCδ : C * δ ≤ ε / 4 := by nlinarith
  obtain ⟨v, hv⟩ := Metric.denseRange_iff.mp he p.2 δ hδ
  have hS' : ∀ᶠ q : X × E in 𝓝 p, q.1 ∈ S := continuous_fst.continuousAt.eventually hS0
  have hδ' : ∀ᶠ q : X × E in 𝓝 p, dist q.2 p.2 < δ :=
    Metric.tendsto_nhds.mp continuous_snd.continuousAt δ hδ
  have hε' : ∀ᶠ q : X × E in 𝓝 p, dist (π q.1 (e v)) (π p.1 (e v)) < ε / 4 :=
    Metric.tendsto_nhds.mp ((hc v).comp continuous_fst).continuousAt (ε / 4) (by positivity)
  have hdist : ∀ y, ‖π y‖ ≤ C → ∀ a b : E, dist (π y a) (π y b) ≤ C * dist a b :=
    fun y hy a b => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact (π y).le_of_opNorm_le hy _
  filter_upwards [hS', hδ', hε'] with q hqS hqδ hqε
  have h1 : dist (π q.1 q.2) (π q.1 (e v)) ≤ 2 * (ε / 4) :=
    calc dist (π q.1 q.2) (π q.1 (e v)) ≤ C * dist q.2 (e v) := hdist _ (hCS _ hqS) _ _
      _ ≤ C * (δ + δ) := mul_le_mul_of_nonneg_left
          ((dist_triangle _ p.2 _).trans (add_le_add hqδ.le hv.le)) hC
      _ ≤ 2 * (ε / 4) := by nlinarith
  have h3 : dist (π p.1 (e v)) (π p.1 p.2) ≤ ε / 4 :=
    calc dist (π p.1 (e v)) (π p.1 p.2) ≤ C * dist (e v) p.2 := hdist _ hCp _ _
      _ ≤ C * δ := mul_le_mul_of_nonneg_left (by rw [dist_comm]; exact hv.le) hC
      _ ≤ ε / 4 := hCδ
  calc dist (π q.1 q.2) (π p.1 p.2) ≤ dist (π q.1 q.2) (π q.1 (e v)) +
        dist (π q.1 (e v)) (π p.1 (e v)) + dist (π p.1 (e v)) (π p.1 p.2) :=
      dist_triangle4 _ _ _ _
    _ < ε := by linarith

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

/-- The translation bound on the Hilbert space side: for compact `C ⊆ G` there is `B ≥ 0` with
`‖g F‖ ≤ B ‖F‖` for `g ∈ C` and all smooth vectors `F`. -/
theorem exists_norm_embed_translation_le {C : Set G} (hC : IsCompact C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g ∈ C, ∀ F : P.normalizedInductionSmooth σ ν,
      ‖P.normalizedInductionEmbed σ ν (P.normalizedInductionTranslation σ ν g F)‖ ≤
        B * ‖P.normalizedInductionEmbed σ ν F‖ := by
  obtain ⟨B, hB⟩ := P.exists_norm_restrict_translation_le σ ν hC
  refine ⟨max B 0, le_max_right _ _, fun g hg F => ?_⟩
  exact (hB g hg F).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

theorem exists_norm_embed_translation_le_singleton (g : G) :
    ∃ B : ℝ, ∀ F : P.normalizedInductionSmooth σ ν,
      ‖P.normalizedInductionEmbed σ ν (P.normalizedInductionTranslation σ ν g F)‖ ≤
        B * ‖P.normalizedInductionEmbed σ ν F‖ := by
  obtain ⟨B, -, hB⟩ := P.exists_norm_embed_translation_le σ ν (isCompact_singleton (x := g))
  exact ⟨B, hB g (Set.mem_singleton _)⟩

/-- The bounded extension of the left translation by `g` from the smooth vectors to
`normalizedInductionSpace P σ ν`. -/
def normalizedInductionOperator (g : G) :
    P.normalizedInductionSpace σ ν →L[ℂ] P.normalizedInductionSpace σ ν :=
  ((P.normalizedInductionEmbed σ ν).comp (P.normalizedInductionTranslation σ ν g)).extendOfNorm
    (P.normalizedInductionEmbed σ ν)

theorem normalizedInductionOperator_embed (g : G) (F : P.normalizedInductionSmooth σ ν) :
    P.normalizedInductionOperator σ ν g (P.normalizedInductionEmbed σ ν F) =
      P.normalizedInductionEmbed σ ν (P.normalizedInductionTranslation σ ν g F) :=
  LinearMap.extendOfNorm_eq (P.denseRange_normalizedInductionEmbed σ ν)
    (P.exists_norm_embed_translation_le_singleton σ ν g) F

theorem ext_of_normalizedInductionEmbed
    {S T : P.normalizedInductionSpace σ ν →L[ℂ] P.normalizedInductionSpace σ ν}
    (h : ∀ F : P.normalizedInductionSmooth σ ν,
      S (P.normalizedInductionEmbed σ ν F) = T (P.normalizedInductionEmbed σ ν F)) : S = T :=
  ContinuousLinearMap.ext (congrFun
    ((P.denseRange_normalizedInductionEmbed σ ν).equalizer S.continuous T.continuous (funext h)))

/-- **The normalized induced representation** on `normalizedInductionSpace P σ ν`: the bounded
extension of the left translations `(g F)(x) = F(g⁻¹ x)` of the smooth vectors. -/
def normalizedInductionRep :
    G →* (P.normalizedInductionSpace σ ν →L[ℂ] P.normalizedInductionSpace σ ν) where
  toFun := P.normalizedInductionOperator σ ν
  map_one' := by
    apply P.ext_of_normalizedInductionEmbed σ ν
    intro F
    rw [normalizedInductionOperator_embed, map_one]
    rfl
  map_mul' g h := by
    apply P.ext_of_normalizedInductionEmbed σ ν
    intro F
    simp only [mul_apply_eq_comp, normalizedInductionOperator_embed, map_mul,
      Module.End.mul_apply]

theorem normalizedInductionRep_embed (g : G) (F : P.normalizedInductionSmooth σ ν) :
    P.normalizedInductionRep σ ν g (P.normalizedInductionEmbed σ ν F) =
      P.normalizedInductionEmbed σ ν (P.normalizedInductionTranslation σ ν g F) :=
  P.normalizedInductionOperator_embed σ ν g F

/-- The operator norms of `normalizedInductionRep P σ ν g` are bounded for `g` in a compact
set. -/
theorem exists_opNorm_normalizedInductionRep_le {C : Set G} (hC : IsCompact C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g ∈ C, ‖P.normalizedInductionRep σ ν g‖ ≤ B := by
  obtain ⟨B, hB, hBC⟩ := P.exists_norm_embed_translation_le σ ν hC
  exact ⟨B, hB, fun g hg =>
    LinearMap.opNorm_extendOfNorm_le (P.denseRange_normalizedInductionEmbed σ ν) hB (hBC g hg)⟩

theorem continuous_normalizedInductionRep_embed (F : P.normalizedInductionSmooth σ ν) :
    Continuous fun g : G =>
      P.normalizedInductionRep σ ν g (P.normalizedInductionEmbed σ ν F) := by
  have h : Continuous fun g : G =>
      P.normalizedInductionCompactRestriction σ ν (P.normalizedInductionTranslation σ ν g F) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun p : G × R.maximalCompact => F.1 (p.1⁻¹ * p.2)
    exact (continuous_of_mem_normalizedInductionSmooth F.2).comp
      (continuous_fst.inv.mul (continuous_subtype_val.comp continuous_snd))
  have h2 : Continuous fun g : G =>
      P.normalizedInductionRestrict σ ν (P.normalizedInductionTranslation σ ν g F) :=
    (ContinuousMap.toLp (E := σ.Space) 2 R.maximalCompactHaar ℂ).continuous.comp h
  simp only [normalizedInductionRep_embed]
  exact Topology.IsInducing.subtypeVal.continuous_iff.mpr h2

/-- **Joint continuity** of the normalized induced representation. -/
theorem isContinuousRepresentation_normalizedInductionRep :
    Langlands.Archimedean.IsContinuousRepresentation (P.normalizedInductionRep σ ν) := by
  have := R.locallyCompactSpace
  show Continuous fun p : G × P.normalizedInductionSpace σ ν => P.normalizedInductionRep σ ν p.1 p.2
  refine continuous_apply_of_denseRange (fun g => P.normalizedInductionRep σ ν g)
    (P.denseRange_normalizedInductionEmbed σ ν) (fun g => ?_)
    (P.continuous_normalizedInductionRep_embed σ ν)
  obtain ⟨S, hS, hS0⟩ := exists_compact_mem_nhds g
  obtain ⟨C, hC, hCS⟩ := P.exists_opNorm_normalizedInductionRep_le σ ν hS
  exact ⟨S, hS0, C, hC, hCS⟩

/-- The second half of `NormalizedInductionStatement` for one group, parabolic pair, `σ` and
`ν`. -/
theorem exists_normalizedInductionRep :
    ∃ π : G →* (P.normalizedInductionSpace σ ν →L[ℂ] P.normalizedInductionSpace σ ν),
      Langlands.Archimedean.IsContinuousRepresentation π ∧
        ∀ (g : G) (F : P.normalizedInductionSmooth σ ν),
          π g (P.normalizedInductionEmbed σ ν F) =
            P.normalizedInductionEmbed σ ν (P.normalizedInductionTranslation σ ν g F) :=
  ⟨P.normalizedInductionRep σ ν, P.isContinuousRepresentation_normalizedInductionRep σ ν,
    P.normalizedInductionRep_embed σ ν⟩

end ParabolicPair

end Langlands.RealReductive
