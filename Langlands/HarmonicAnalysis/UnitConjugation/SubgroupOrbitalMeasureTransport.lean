import Langlands.Analysis.Local.QuotientInvariantComparison
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupOrbitalDistribution

/-! # Quotient measure transport to an open subgroup orbit -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function MeasureTheory QuotientIntegration Set _root_.Topology

variable {G D : Type*} [Group G] [Group D] (p : G →* D) (T : Subgroup D)

/-- Projection from the quotient by the full preimage of `T` into `T \ D`. -/
def subgroupOrbitQuotientMap : LeftQuotient (T.comap p) → LeftQuotient T :=
  Quotient.map' p (by
    intro x y h
    simpa only [QuotientGroup.rightRel_apply, Subgroup.mem_comap, map_mul, map_inv] using h)

@[simp] theorem subgroupOrbitQuotientMap_mk (g : G) :
    subgroupOrbitQuotientMap p T (leftQuotientMap (T.comap p) g) = leftQuotientMap T (p g) :=
  rfl

theorem range_subgroupOrbitQuotientMap :
    range (subgroupOrbitQuotientMap p T) = subgroupOrbitCell T p.range := by
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨g, rfl⟩ := Quotient.exists_rep z
    exact ⟨p g, ⟨g, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨leftQuotientMap (T.comap p) g, rfl⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace D] [IsTopologicalGroup D]

theorem isOpenEmbedding_subgroupOrbitQuotientMap (hp : Continuous p) (hopen : IsOpenMap p) :
    IsOpenEmbedding (subgroupOrbitQuotientMap p T) := by
  let e := subgroupOrbitQuotientMap p T
  have he : e ∘ leftQuotientMap (T.comap p) = leftQuotientMap T ∘ p := rfl
  have hq := leftQuotient_isOpenQuotientMap (T.comap p)
  have hq' := leftQuotient_isOpenQuotientMap T
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hq.isQuotientMap.continuous_iff.mpr (he ▸ hq'.continuous.comp hp)) ?_ ?_
  · intro x y
    refine Quotient.inductionOn₂ x y (fun g h hgh => Quotient.sound ?_)
    have hrel : QuotientGroup.rightRel T (p g) (p h) := Quotient.exact hgh
    simpa only [QuotientGroup.rightRel_apply, Subgroup.mem_comap, map_mul, map_inv] using hrel
  · intro U hU
    have h := (hq'.isOpenMap.comp hopen) (leftQuotientMap (T.comap p) ⁻¹' U)
      (hq.continuous.isOpen_preimage _ hU)
    rw [← he, image_comp, image_preimage_eq _ hq.surjective] at h
    exact h

theorem subgroupOrbitQuotientMap_rightTranslate (g : G) (q : LeftQuotient (T.comap p)) :
    subgroupOrbitQuotientMap p T (rightTranslate (T.comap p) g q) =
      rightTranslate T (p g) (subgroupOrbitQuotientMap p T q) := by
  induction q using Quotient.inductionOn with
  | h x => exact congrArg (leftQuotientMap T) (map_mul p x g)

/-- An invariant quotient measure upstairs pushes forward to a positive multiple of
the restriction of a full-support invariant quotient measure to the subgroup orbit. -/
theorem exists_pos_map_subgroupOrbitQuotientMap [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (LeftQuotient (T.comap p))]
    [BorelSpace (LeftQuotient (T.comap p))] [MeasurableSpace (LeftQuotient T)]
    [BorelSpace (LeftQuotient T)]
    (hp : Continuous p) (hopen : IsOpenMap p) (hT : IsClosed (T : Set D))
    (Γ : Subgroup D) [Γ.Normal] (hΓ : p.range = Γ)
    (μC : Measure (T.comap p)) [μC.IsHaarMeasure] [μC.IsMulRightInvariant] [μC.Regular]
    (νG : Measure (LeftQuotient (T.comap p))) [νG.Regular] (hνG : νG ≠ 0)
    (hrightG : ∀ g, MeasurePreserving (rightTranslate (T.comap p) g) νG νG)
    (νD : Measure (LeftQuotient T)) [νD.Regular] [νD.IsOpenPosMeasure]
    (hrightD : ∀ d, MeasurePreserving (rightTranslate T d) νD νD) :
    ∃ c : ℝ, 0 < c ∧
      νG.map (subgroupOrbitQuotientMap p T) = ENNReal.ofReal c • νD.restrict (subgroupOrbitCell T Γ) := by
  let e := subgroupOrbitQuotientMap p T
  have he := isOpenEmbedding_subgroupOrbitQuotientMap p T hp hopen
  have hme : MeasurableEmbedding e := he.measurableEmbedding
  have hRange : range e = subgroupOrbitCell T Γ := hΓ ▸ range_subgroupOrbitQuotientMap p T
  have hΓopen : IsOpen (Γ : Set D) := by
    rw [← hΓ]
    change IsOpen (range p)
    rw [← image_univ]
    exact hopen _ isOpen_univ
  let ρ := νD.comap e
  let : ρ.Regular := Measure.Regular.comap' νD he
  have hmap : ρ.map e = νD.restrict (subgroupOrbitCell T Γ) := by
    rw [hme.map_comap, hRange]
  have hρ : ρ ≠ 0 := by
    intro hz
    have hz' := congrArg (fun m : Measure (LeftQuotient T) => m univ) hmap
    rw [hz, Measure.map_zero, Measure.coe_zero, Pi.zero_apply, Measure.restrict_apply_univ] at hz'
    have hne : (subgroupOrbitCell T Γ).Nonempty :=
      ⟨leftQuotientMap T 1, 1, Γ.one_mem, rfl⟩
    exact ((isClopen_subgroupOrbitCell T Γ hΓopen).2.measure_ne_zero νD hne) hz'.symm
  have hrightρ (g : G) : MeasurePreserving (rightTranslate (T.comap p) g) ρ ρ := by
    have hgG : Measurable (rightTranslate (T.comap p) g) :=
      (rightTranslate (T.comap p) g).continuous.measurable
    have hgΓ : p g ∈ Γ := hΓ ▸ ⟨g, rfl⟩
    have hgD := measurePreserving_rightTranslate_restrict_subgroupOrbitCell T Γ hΓopen νD
      hgΓ (hrightD (p g))
    refine ⟨hgG, hme.map_injective ?_⟩
    have hcomm : e ∘ rightTranslate (T.comap p) g = rightTranslate T (p g) ∘ e :=
      funext (subgroupOrbitQuotientMap_rightTranslate p T g)
    rw [Measure.map_map hme.measurable hgG, hcomm,
      ← Measure.map_map hgD.measurable hme.measurable, hmap, hgD.map_eq]
  obtain ⟨c, hc, h⟩ := exists_pos_smul_eq_of_rightInvariant_quotient
    (T.comap p) (hT.preimage hp) μC νG ρ hνG hρ hrightG hrightρ
  refine ⟨c, hc, ?_⟩
  change νG.map e = ENNReal.ofReal c • νD.restrict _
  rw [h, Measure.map_smul _ hme.measurable.aemeasurable, hmap]

end Langlands.HarmonicAnalysis.UnitConjugation
