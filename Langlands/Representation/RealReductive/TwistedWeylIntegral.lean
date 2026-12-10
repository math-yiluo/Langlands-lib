import Langlands.Geometry.Manifold.LinearLieGroup.ConjugationPushforward
import Langlands.Analysis.Local.QuotientMeasureExistence
import Mathlib.Tactic.Group

/-! # Integrating over the regular branches of a conjugation map -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.TwistedWeyl

open Langlands.LinearLieGroup Langlands.QuotientIntegration
open MeasureTheory MeasureTheory.Measure Set _root_.Topology
open scoped ENNReal

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]
variable {G : Subgroup Aˣ} {V : Submodule ℝ A} (h : IsExpLieAlgebra G V)
variable [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
variable {H : Subgroup G} [MeasurableSpace H] [BorelSpace H]
variable [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
variable [BorelSpace (LeftQuotient H × H)]
variable (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
variable (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant] [IsFiniteMeasure μH]
variable {W : Submodule ℝ V} (hH : h.IsAbelianLieSubgroup H W)

/-- The local conjugation measure comparison, summed on an open set of regular parameters
with constant finite multiplicity, in whole-group orbital integrals. -/
theorem integral_conjOrbit_on_open (ν : Measure (LeftQuotient H)) [SFinite ν]
    (hHc : IsClosed (H : Set G)) (hν : IsCompatible H μG μH ν)
    {S : Set H} (hS : IsOpen S)
    (hreg : ∀ u ∈ S, h.weylDenominator W (u : G) ≠ 0)
    {d : ℕ} (hd : 0 < d)
    (hfiber : ∀ y ∈ conjOrbitMap H hH.mul_comm '' ((univ : Set (LeftQuotient H)) ×ˢ S),
      Nat.card {z : LeftQuotient H × H // z ∈ (univ : Set (LeftQuotient H)) ×ˢ S ∧
        conjOrbitMap H hH.mul_comm z = y} = d)
    (f : G → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfo : ∀ y, y ∉ conjOrbitMap H hH.mul_comm '' ((univ : Set (LeftQuotient H)) ×ˢ S) → f y = 0)
    (hcomp : ∀ u ∈ S, HasCompactSupport (fun x : G => f (x⁻¹ * (u : G) * x))) :
    (μH univ).toReal • ((d : ℝ) • ∫ y, f y ∂μG) =
      ∫ u in S, |h.weylDenominator W (u : G)| • (∫ x, f (x⁻¹ * (u : G) * x) ∂μG) ∂μH := by
  let : SecondCountableTopology (LeftQuotient H) :=
    (leftQuotient_isOpenQuotientMap H).secondCountableTopology
  let : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology (H : Set G))
  let Φ := conjOrbitMap H hH.mul_comm
  let D : H → ℝ≥0∞ := fun u => ENNReal.ofReal |h.weylDenominator W (u : G)|
  let νH := μH.withDensity D
  let Z := (univ : Set (LeftQuotient H)) ×ˢ S
  let b := Module.finBasis ℝ V
  obtain ⟨U, hU⟩ := W.exists_isCompl
  let p : V →ₗ[ℝ] V := W.subtype.comp (Submodule.projectionOnto W U hU)
  have hpW (X : V) : p X ∈ W := (Submodule.projectionOnto W U hU X).property
  have hWp (X : V) (hX : X ∈ W) : p X = X :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hU ⟨X, hX⟩)
  have hp (X : V) : p (p X) = p X := hWp _ (hpW _)
  have hΦm : Measurable Φ := (continuous_conjOrbitMap H hH.mul_comm).measurable
  have hmap : ((ν.prod νH).restrict Z).map Φ = (d : ℝ≥0∞) • μG.restrict (Φ '' Z) := by
    refine Langlands.Analysis.map_restrict_eq_smul_of_locally Φ hΦm _ μG
      (isOpen_univ.prod hS) ?_ hd hfiber
    rintro ⟨q, u⟩ hu
    obtain ⟨x, rfl⟩ := (leftQuotient_isOpenQuotientMap H).surjective q
    exact h.exists_conjOrbitMap_pushforward μG μH ν hHc hν b hp hpW hWp hH x u (hreg u hu.2)
  have hmap' : (ν.prod (νH.restrict S)).map Φ = (d : ℝ≥0∞) • μG.restrict (Φ '' Z) := by
    rw [← Measure.restrict_univ (μ := ν), Measure.prod_restrict, hmap]
  have hif : Integrable f ((ν.prod (νH.restrict S)).map Φ) := by
    rw [hmap']
    exact ((hf.integrable_of_hasCompactSupport hfc).integrableOn).smul_measure (by simp)
  have hifΦ := hif.comp_measurable hΦm
  have hD : Measurable D := ENNReal.measurable_ofReal.comp
    (h.continuous_weylDenominator hH).abs.measurable
  have hDfin : ∀ᵐ u ∂(μH.restrict S), D u < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he : (d : ℝ) • ∫ y, f y ∂μG =
      ∫ u in S, |h.weylDenominator W (u : G)| • (∫ q, f (Φ (q, u)) ∂ν) ∂μH := by
    calc
      _ = ∫ y, f y ∂((ν.prod (νH.restrict S)).map Φ) := by
        rw [hmap', integral_smul_measure, ENNReal.toReal_natCast,
          setIntegral_eq_integral_of_forall_compl_eq_zero hfo]
      _ = ∫ z, f (Φ z) ∂(ν.prod (νH.restrict S)) :=
        integral_map hΦm.aemeasurable hif.aestronglyMeasurable
      _ = ∫ u, (∫ q, f (Φ (q, u)) ∂ν) ∂(νH.restrict S) := integral_prod_symm _ hifΦ
      _ = _ := by
        change ∫ u, (∫ q, f (Φ (q, u)) ∂ν) ∂((μH.withDensity D).restrict S) = _
        rw [restrict_withDensity hS.measurableSet, integral_withDensity_eq_integral_toReal_smul hD hDfin]
        simp only [D, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [he, ← integral_smul]
  refine setIntegral_congr_fun hS.measurableSet fun u hu => ?_
  rw [smul_comm ((μH univ).toReal)]
  congr 1
  let F : G → ℂ := fun x => f (x⁻¹ * (u : G) * x)
  have hF : Continuous F := hf.comp ((continuous_inv.mul continuous_const).mul continuous_id)
  rw [← hν.integral_formula F hF (hcomp u hu), ← integral_smul]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    rw [quotientAverage_mk]
    have hFleft (t : H) : F (t.val * x) = F x := by
      change f ((t.val * x)⁻¹ * (u : G) * (t.val * x)) = f (x⁻¹ * (u : G) * x)
      congr 1
      calc
        _ = x⁻¹ * (t.val⁻¹ * ((u : G) * t.val)) * x := by group
        _ = _ := by rw [← hH.mul_comm t.val t.2 u u.2]; group
    simp only [hFleft, integral_const, measureReal_def]
    rfl

/-- A compact fibre over regular parameters is finite, by injectivity on each local chart. -/
theorem finite_of_isCompact_regularFibre (ν : Measure (LeftQuotient H))
    (hHc : IsClosed (H : Set G)) (hν : IsCompatible H μG μH ν) {S : Set H}
    (hreg : ∀ u ∈ S, h.weylDenominator W (u : G) ≠ 0) {y : G}
    (hcy : IsCompact {z : LeftQuotient H × H | z.2 ∈ S ∧ conjOrbitMap H hH.mul_comm z = y}) :
    Finite {z : LeftQuotient H × H // z.2 ∈ S ∧ conjOrbitMap H hH.mul_comm z = y} := by
  apply hcy.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro z hz
  let b := Module.finBasis ℝ V
  obtain ⟨U, hU⟩ := W.exists_isCompl
  let p : V →ₗ[ℝ] V := W.subtype.comp (Submodule.projectionOnto W U hU)
  have hpW (X : V) : p X ∈ W := (Submodule.projectionOnto W U hU X).property
  have hWp (X : V) (hX : X ∈ W) : p X = X :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hU ⟨X, hX⟩)
  obtain ⟨g, hg⟩ := (leftQuotient_isOpenQuotientMap H).surjective z.1
  obtain ⟨R, hzR, hRo, hEmb, _⟩ := h.exists_conjOrbitMap_pushforward μG μH ν hHc hν b
    (fun X => hWp _ (hpW _)) hpW hWp hH g z.2 (hreg z.2 hz.1)
  have hzR' : z ∈ R := by rwa [hg, Prod.mk.eta] at hzR
  refine ⟨R, hRo, ?_⟩
  ext x
  constructor
  · intro hx
    have he := hEmb.injective
      (a₁ := ⟨x, hx.1⟩) (a₂ := ⟨z, hzR'⟩) (hx.2.2.trans hz.2.symm)
    exact congrArg Subtype.val he
  · rintro rfl
    exact ⟨hzR', hz⟩


end Langlands.RealReductive.TwistedWeyl
