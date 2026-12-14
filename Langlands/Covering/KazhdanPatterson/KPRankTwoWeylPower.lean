import Langlands.Covering.KazhdanPatterson.KPWeylTorusPowerIntegral
import Langlands.Covering.KazhdanPatterson.KPTraceStarOrbits
import Langlands.Covering.KazhdanPatterson.KPRankTwoPrincipalStarValue
import Langlands.BaseChange.WeylIntegrationFormula
import Langlands.Analysis.Local.QuotientCompatibleScaling

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.RankTwoMatching

open MeasureTheory QuotientIntegration BaseChange
open JacquetLanglands (IsRegularSemisimple)
open TraceFormula (orbitalIntegral)
open scoped Classical
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

private theorem transport_unique {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {T U : Subgroup G} (e : T = U) (hT : IsClosed (T : Set G))
    {μ : Measure G} {μT : Measure T} {μU : Measure U} [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    [μU.IsMulRightInvariant]
    {ν : Measure (LeftQuotient T)} {ν' : Measure (LeftQuotient U)}
    (hc : IsCompatible T μ μT ν) (hc' : IsCompatible U μ μU ν')
    (he : Measure.map Subtype.val μT = Measure.map Subtype.val μU) :
    transportOrbitalMeasure e ν = ν' := by
  subst U
  have h := (MeasurableEmbedding.subtype_coe hT.measurableSet).map_injective he
  subst μU
  exact IsCompatible.unique hT hc hc'

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma root_centralizer {x y : GeneralLinear 2 F} (hy : IsRegularSemisimple y) (h : x ^ n = y) :
    glCentralizer y = glCentralizer x := by
  subst y
  exact glCentralizer_pow_of_regular hy

local notation "Δ" => kpWeylDiscriminantFactor

private lemma weight (T : WeylTorus F 2) (x : T.val) :
    (T.integrationWeight x : ℂ) = ((Nat.card T.RationalWeylGroup : ℂ)⁻¹) * (Δ x.val : ℂ)^2 := by
  rw [WeylTorus.integrationWeight, Complex.ofReal_div, Complex.ofReal_natCast, div_eq_mul_inv,
    mul_comm, ← Complex.ofReal_pow, kpWeylDiscriminantFactor, Real.sq_sqrt (apply_nonneg _ _)]

variable [MeasurableSpace (GeneralLinear 2 F)] [BorelSpace (GeneralLinear 2 F)]

set_option maxHeartbeats 1300000 in
theorem integral_of_fibres [CharZero F] [NeZero n] (power : KPWeylTorusPowerIntegralStatement)
    (μ : Measure (GeneralLinear 2 F)) [μ.IsHaarMeasure] {f g : GeneralLinear 2 F → ℂ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ (y : GeneralLinear 2 F) (hy : IsRegularSemisimple y)
      (ν : Measure (LeftQuotient (glCentralizer y))), ν.Regular →
      (∀ a, MeasurePreserving (rightTranslate (glCentralizer y) a) ν ν) →
      (Δ y : ℂ)^2 * orbitalIntegral y ν g =
        ∑ᶠ (x : GeneralLinear 2 F) (hx : x ^ n = y), (Δ x : ℂ)^2 *
          orbitalIntegral x (transportOrbitalMeasure (root_centralizer hy hx) ν) f) :
    (∫ y, g y ∂μ) = (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ)^2 * ∫ x, f x ∂μ := by
  let _ := LocalFieldTopology.generalLinear_t2Space F 2
  let _ := LocalFieldTopology.generalLinear_locallyCompactSpace F 2
  let _ := LocalFieldTopology.generalLinear_secondCountableTopology F 2
  obtain ⟨S, hS⟩ := WeylTorus.exists_isRepresentativeSet F 2
  let _ (T : S) : LocallyCompactSpace T.val.val := T.val.isClosed_val.locallyCompactSpace
  let μT (T : S) : Measure T.val.val := Measure.haar
  obtain ⟨_, μC, ν, hc, hw⟩ := weylIntegrationFormula F 2 μ S hS μT (fun T => by
    dsimp [μT]; infer_instance)
  obtain ⟨_, hf', _, ef⟩ := hw f hf
  obtain ⟨_, hg', _, eg⟩ := hw g hg
  rw [eg, ef, ← tsum_mul_left]
  apply tsum_congr
  intro T
  have : (μT T).IsHaarMeasure := by dsimp [μT]; infer_instance
  refine power F 2 n T.val (μT T) _ _ (hf' T) (hg' T) (fun y hy => dite_eq_right hy) ?_
  intro y hy
  obtain ⟨_, _, hmy, hcy⟩ := hc T ⟨y, hy⟩
  dsimp only
  rw [dite_eq_left hy, weight, mul_assoc, h y.val hy _ hcy.regular hcy.right_invariant,
    mul_finsum]
  apply finsum_congr
  intro x
  rw [finsum_eq_dif, finsum_eq_if]
  by_cases hx : x ^ n = y.val
  swap
  · rw [dite_eq_right hx, ite_eq_right hx, mul_zero]
  rw [dite_eq_left hx, ite_eq_left hx]
  have he := root_centralizer hy hx
  have htx : x ∈ T.val.val := by
    rw [← T.val.glCentralizer_eq_of_regularPoint ⟨y, hy⟩, he, glCentralizer_eq_centralizer,
      Subgroup.mem_centralizer_singleton_iff]
  have hx' : (⟨x, htx⟩ : T.val.val) ∈ T.val.regularPoints :=
    rankTwo_regular_of_power (n := n) (hx.symm ▸ (show IsRegularSemisimple y.val from hy))
  obtain ⟨_, _, hmx, hcx⟩ := hc T ⟨⟨x, htx⟩, hx'⟩
  have eq := transport_unique he (isClosed_glCentralizer _) hcy hcx (hmy.trans hmx.symm)
  rw [eq, dite_eq_left htx, dite_eq_left hx', weight, mul_assoc]

end Langlands.KazhdanPatterson.RankTwoMatching
