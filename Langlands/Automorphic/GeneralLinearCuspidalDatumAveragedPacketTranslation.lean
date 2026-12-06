import Langlands.Automorphic.GeneralLinearCuspidalDatumPacketTranslation
import Langlands.Automorphic.GeneralLinearSummandCompactFinite
import Langlands.Global.AdelicL2FiniteVectorDensity
import Langlands.Global.AdelicGroupDiscreteSpectrumReduction
import Langlands.Representation.Archimedean.CompactSmoothApproximation

/-! # Translation of packet spans from compact averages of translates -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
  Langlands.Global.AdelicGroupPoints RestrictionSplitCentre
  Langlands.Automorphic.GroupSchemeFunctions Langlands.CompactRepresentativeWeights
  Langlands.Automorphic.CuspidalFixedSmoothDensity

private local instance (F : Type) [Field F] (n : ℕ) :
    IsAffine (groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  isAffine_groupScheme (Fin n) _

private local instance (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin n)).smooth
  inferInstance

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ) {k : ℕ}
  (d : Fin (k + 1) → ℕ) (hd : ∑ j, (d j + 1) = r + 1)

local notation "G" => groupScheme (Fin (r + 1)) (CommRingCat.of F)
local notation "V" => Lp ℂ 2 (canonicalMeasure F G)
local notation "A" => AdelicGroupPoints F G
local notation "hG" => isConnectedReductive_generalLinear F (Fin (r + 1))
local notation "act" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "K∞" => standardInfiniteCompact F (r + 1)
local notation "μK" => Langlands.Analysis.compactProbabilityHaar K∞

private local instance : MeasurableSpace K∞ := borel _
private local instance : BorelSpace K∞ := ⟨rfl⟩

/-- Averages of right translates of packet classes over the standard archimedean
compact subgroup, against continuous weights with finite-dimensional left
translation orbits, lie in the closed span of the packet classes of the shape. -/
def GeneralLinearCuspidalDatumAveragedPacketTranslationStatement : Prop :=
  ∀ a : A, ∀ u ∈ cuspidalDatumShapePacketClasses F r d hd,
    ∀ w ∈ (finiteWeights : StarSubalgebra ℂ C(K∞, ℂ)),
      (∫ κ, w κ • act (compactParameter F r κ) (act a u) ∂μK) ∈
        cuspidalDatumShapePacketSpan F r d hd

omit [CompactSpace (AdeleQuotient F)] in
/-- Every vector of canonical `L²` is a limit of its averages over the standard
archimedean compact subgroup against weights with finite left translation orbits. -/
theorem mem_closure_compactFiniteAverages (x : V) :
    x ∈ closure {y | ∃ w ∈ (finiteWeights : StarSubalgebra ℂ C(K∞, ℂ)),
      y = ∫ κ, w κ • act (compactParameter F r κ) x ∂μK} := by
  classical
  let Fo : C(K∞, V) := ⟨fun κ => act (compactParameter F r κ) x,
    (continuous_canonicalL2RightAction_orbit hG x).comp (compactParameter F r).continuous⟩
  have hFo (κ : K∞) : Fo κ = act (compactParameter F r κ) x := rfl
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hU : {κ : K∞ | ‖Fo κ - x‖ < ε / 2} ∈ 𝓝 (1 : K∞) := by
    refine IsOpen.mem_nhds (isOpen_lt (Fo.continuous.sub continuous_const).norm
      continuous_const) ?_
    change ‖act (compactParameter F r 1) x - x‖ < ε / 2
    rw [compactParameter_one, map_one, Module.End.one_apply, sub_self, norm_zero]
    exact half_pos hε
  obtain ⟨a, haU, ha1, hanorm⟩ :=
    Langlands.Archimedean.CompactSmoothAverage.exists_normalized_weight μK (1 : K∞) hU
  have h1 : ‖(∫ κ, a κ • Fo κ ∂μK) - x‖ ≤ ε / 2 :=
    Langlands.Archimedean.CompactSmoothAverage.norm_integral_average_sub_le_of_support μK a Fo x
      ha1 hanorm (fun κ hκ => (haU κ hκ).le)
  have hdense := dense_finiteWeights (compactComplexRepresentation F (r + 1))
    continuous_compactComplexRepresentation_orbit compactComplexRepresentation_injective
  set δ : ℝ := ε / (2 * (‖x‖ + 1)) with hδ
  have hδpos : 0 < δ := div_pos hε (by positivity)
  obtain ⟨b, hball, hb⟩ := Metric.dense_iff.mp hdense a δ hδpos
  have hint (c : C(K∞, ℂ)) : Integrable (fun κ => c κ • Fo κ) μK :=
    (c.continuous.smul Fo.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : ‖(∫ κ, a κ • Fo κ ∂μK) - ∫ κ, b κ • Fo κ ∂μK‖ ≤ δ * ‖x‖ := by
    rw [← integral_sub (hint a) (hint b)]
    have hbound : ∀ᵐ κ ∂μK, ‖a κ • Fo κ - b κ • Fo κ‖ ≤ δ * ‖x‖ :=
      Eventually.of_forall fun κ => by
        rw [← sub_smul, norm_smul, hFo, norm_canonicalL2RightAction hG]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
        have hab : dist a b < δ := by
          rw [dist_comm]
          exact Metric.mem_ball.mp hball
        exact ((a - b).norm_coe_le_norm κ).trans (by rw [← dist_eq_norm]; exact hab.le)
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hbound
  refine ⟨∫ κ, b κ • Fo κ ∂μK, ⟨b, hb, rfl⟩, ?_⟩
  have h3 : δ * ‖x‖ < ε / 2 := by
    rw [hδ, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [norm_nonneg x]
  calc dist x (∫ κ, b κ • Fo κ ∂μK)
      = ‖(x - ∫ κ, a κ • Fo κ ∂μK) + ((∫ κ, a κ • Fo κ ∂μK) - ∫ κ, b κ • Fo κ ∂μK)‖ := by
        rw [dist_eq_norm]; abel_nf
    _ ≤ ‖x - ∫ κ, a κ • Fo κ ∂μK‖ +
        ‖(∫ κ, a κ • Fo κ ∂μK) - ∫ κ, b κ • Fo κ ∂μK‖ := norm_add_le _ _
    _ < ε := by rw [norm_sub_rev] at h1; linarith

/-- The translation property of the closed packet span follows from its compact
averaged form. -/
theorem generalLinearCuspidalDatumPacketTranslation_of_averaged
    (h : GeneralLinearCuspidalDatumAveragedPacketTranslationStatement F r d hd) :
    GeneralLinearCuspidalDatumPacketTranslationStatement F r d hd := by
  intro a u hu
  have hClosed : IsClosed (cuspidalDatumShapePacketSpan F r d hd : Set V) :=
    Submodule.isClosed_topologicalClosure _
  refine closure_minimal ?_ hClosed (mem_closure_compactFiniteAverages F r (act a u))
  rintro y ⟨w, hw, rfl⟩
  exact h a u hu w hw

end Langlands.Automorphic.DiscreteHeckeIsolation
