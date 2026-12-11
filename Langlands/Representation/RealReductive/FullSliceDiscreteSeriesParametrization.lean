import Langlands.Representation.RealReductive.CompactCentreTemperedProof
import Langlands.Representation.RealReductive.DiscreteSeriesParametrizationStatement
import Langlands.Representation.RealReductive.FullSliceDiscreteSeriesCharacterFormula
import Langlands.Representation.RealReductive.ZeroGroupRestriction
import Langlands.Representation.RealReductive.ZeroGroupTestFunction

/-! # Discrete-series parameter existence on a full norm-one slice -/

noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped Langlands.RealReductive

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- View a Hilbert representation of a full norm-one subgroup as a representation of the group. -/
def fullSliceHilbertExtension (h₀ : R.zeroGroup = ⊤)
    (τ : HilbertRepresentation.{v, w} R.zeroGroup) : HilbertRepresentation.{v, w} G where
  Space := τ.Space
  action := τ.action.comp (R.fullSliceEquiv h₀).symm.toMonoidHom
  continuous_action := τ.continuous_action.comp
    ((R.fullSliceEquiv h₀).symm.continuous.prodMap continuous_id)

theorem restrict_fullSliceHilbertExtension (h₀ : R.zeroGroup = ⊤)
    (τ : HilbertRepresentation.{v, w} R.zeroGroup) :
    (R.fullSliceHilbertExtension h₀ τ).restrict R.zeroGroup = τ := by
  cases τ
  rfl

/-- Parametrization on the norm-one group supplies regular parameter existence on the full slice. -/
theorem fullSliceRegularParameterExistence_of_discreteSeriesParametrization
    (hI : R.IsInnerType) (hParam : DiscreteSeriesParametrizationStatement.{u, v, w} R) :
    ConnectedSpace G → R.zeroGroup = ⊤ →
      ∀ (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
      ∀ (t : LieSubalgebra ℝ R.lieAlgebra) (lam : t →ₗ[ℝ] ℂ),
        R.IsCompactCartan t → R.IsHarishChandraParameter t lam → R.IsRegularParameter t lam →
        ∃ τ : HilbertRepresentation.{v, w} G, R.IsDiscreteSeriesOfParameter t lam μ τ := by
  intro hConn h₀ μ hμ t lam ht hlam hreg
  let S := R.zeroReductive hI
  let t₀ := R.zeroCartanSubalgebra hI t
  let e := (S).fullSliceEquiv (R.zeroGroup_zeroReductive hI)
  let μ₀ : Measure (S).zeroGroup := μ.map e.symm
  let : ConnectedSpace R.zeroGroup :=
    (R.fullSliceEquiv h₀).toHomeomorph.connectedSpace_iff.mpr hConn
  let : μ.IsHaarMeasure := hμ
  have hμ₀ : μ₀.IsHaarMeasure := e.symm.isHaarMeasure_map μ
  have hmap : μ₀.map (Subtype.val : (S).zeroGroup → R.zeroGroup) = μ := by
    change (μ.map e.symm).map e = μ
    have he : Measurable (e : (S).zeroGroup → R.zeroGroup) := e.continuous.measurable
    have he' : Measurable (e.symm : R.zeroGroup → (S).zeroGroup) := e.symm.continuous.measurable
    rw [Measure.map_map he he',
      show e ∘ e.symm = id from funext e.apply_symm_apply, Measure.map_id]
  have ht₀ := R.isCompactCartan_zeroCartanSubalgebra hI ht.isEllipticCartan
  have hlam₀ := R.isHarishChandraParameter_zeroCartanFullSlice hI h₀ t ht.1 hlam
  have hreg₀ := (R.isRegularParameter_zeroCartanRootRestriction_iff hI ht.1 lam).mpr hreg
  obtain ⟨τ, hτ⟩ := ((hParam hI inferInstance) μ₀ hμ₀ t₀ ht₀).2.1 _
    ⟨hlam₀, hreg₀⟩
  obtain ⟨_, _, _, _, hIrred, hDiscrete, η, Θ, hΘ, hFormula⟩ := hτ
  let π := R.fullSliceHilbertExtension h₀ τ
  have hRes : π.restrict R.zeroGroup = τ := R.restrict_fullSliceHilbertExtension h₀ τ
  have hSplit (a : R.splitComponent) (x : π.Space) :
      π.action (a : G) x = (((1 : R.splitComponent →* ℂˣ) a : ℂˣ) : ℂ)⁻¹ • x := by
    obtain ⟨X, hX, he⟩ := R.mem_splitComponent.mp a.property
    have hX' := (Submodule.mem_bot ℝ).mp ((R.lieSplitComponent_eq_bot_of_isCompactCartan ht) ▸ hX)
    have ha : (a : G) = 1 := by simpa [hX'] using he.symm
    simp [ha]
  have hIrred' : π.IsIrreducible := (R.isIrreducible_iff_restrict hI 1 π hSplit).mpr
    (hRes.symm ▸ hIrred)
  have hDiscrete' : IsDiscreteSeries R π μ := by
    rw [← hmap]
    rw [← hRes] at hDiscrete
    exact ⟨(R.isUnitaryOnZeroGroup_restrict_iff hI π).mp hDiscrete.1,
      (R.hasLpCoefficients_restrict_iff hI π μ₀ 2).mp hDiscrete.2⟩
  have hη : η = 1 := by
    ext a
    have ha : a = 1 := Subtype.ext (Subgroup.mem_bot.mp ((R.zeroReductive_splitComponent hI) ▸
      a.property))
    rw [ha, map_one, map_one]
  subst η
  refine ⟨π, ht, hlam, hreg, hμ, hIrred', hDiscrete', 1, Θ ∘ e.symm, ?_, ?_⟩
  · have hm := R.measurableEmbedding_zeroGroup_val hI
    refine ⟨hΘ.1.comp e.symm.continuous.continuousOn (fun g hg =>
      (R.isRegular_zeroReductive_iff hI g).mpr hg), ?_, ?_⟩
    · intro f hf
      rw [← hmap, hm.integrable_map_iff]
      exact hΘ.2.1 _ (R.restrict_mem_testFunction hI 1 hf)
    · intro f hf
      rw [← hmap, hm.integral_map, R.hasTraceOn_restrict_iff hI, hRes]
      exact hΘ.2.2 _ (R.restrict_mem_testFunction hI 1 hf)
  · exact R.isDiscreteSeriesCharacterFormula_of_zeroCartanFullSlice hI h₀ t ht lam hFormula

end Langlands.RealReductive.RealReductiveGroup
