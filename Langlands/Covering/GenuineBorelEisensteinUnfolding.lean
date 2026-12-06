import Langlands.Covering.BorelBruhatCosets
import Langlands.Covering.BorelPatternUnfolding
import Langlands.Covering.GenuineBorelAverageComparison
import Langlands.Covering.GenuineBorelLiftConjugation
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # The constant term of a convergent Borel Eisenstein series on a central cover -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open MeasureTheory Langlands.GeneralLinear Langlands.Global NumberField Filter Topology
open scoped ENNReal

universe u v

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  {s : RationalGL K r →* E}

local notation "W" => Equiv.Perm (Fin r)
local notation "N" => FullUpper (Adeles K) r
local notation "Q" => RationalParabolicCosets K (BlockShape.singletons r)

/-- The section translated by the rational inverse permutation and restricted to a lifted upper
unitriangular orbit. -/
def borelWeylSection (s : RationalGL K r →* E) (l : upperUnipotent r (Adeles K) →* E)
    (f : E → ℂ) (g : E) (w : W) (x : N) : ℂ :=
  f (s (permutation r K w⁻¹) * l x.val * g)

private def borelPatternBruhatCosets : (Σ w : W, WeylMinus K w⁻¹) ≃ Q :=
  (Equiv.sigmaCongrRight fun w => weylMinusEquiv (R := K) w⁻¹).trans borelBruhatCosets

variable [TopologicalSpace E] [ContinuousMul E] {p : E →* AdelicGL K r}
  (U : UnipotentLiftFamily p s) (l : upperUnipotent r (Adeles K) →* E)
  (f : E → ℂ) (hf : Continuous f)

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
private local instance : MeasurableSpace N := borel _
private local instance : BorelSpace N := ⟨rfl⟩
private local instance (w : W) : MeasurableSpace (WeylMinus (Adeles K) w⁻¹) := borel _
private local instance (w : W) : BorelSpace (WeylMinus (Adeles K) w⁻¹) := ⟨rfl⟩

variable (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ)

local notation "D" => patternAdeleDomain K (fullUpperPattern (r := r)) fullUpperTransitive
local notation "ν" => patternAdeleMeasure K (fullUpperPattern (r := r)) fullUpperTransitive μ
local notation "S" => borelWeylSection s l f
local notation "series" => genuineEisensteinSeries s (BlockShape.singletons r) f

variable (hl : IsCompatibleBorelLift U l) (hlc : Continuous l)
  (hlrat : ∀ a : upperUnipotent r K, l (rationalUpperUnipotent a) = s a.val)
  (hfB : ∀ γ ∈ (BlockShape.singletons r).parabolic K, ∀ e, f (s γ * e) = f e)

include hlrat hfB in
omit [TopologicalSpace E] [ContinuousMul E] in
private theorem borelWeylSection_term_eq (g : E) (w : W) (q : WeylMinus K w⁻¹) (x : N) :
    f (s (Quotient.out (borelPatternBruhatCosets ⟨w, q⟩)) * (l x.val * g)) =
      S g w (weylMinusRational w⁻¹ K q * x) := by
  change f (s (Quotient.out (borelBruhatCosets ⟨w, weylMinusEquiv w⁻¹ q⟩)) * (l x.val * g)) = _
  rw [borelBruhatCosets_apply, genuineEisensteinSeries_term_eq hfB]
  change f (s (permutation r K w⁻¹ * q.val.val) * (l x.val * g)) =
    f (s (permutation r K w⁻¹) * l (rationalUpperUnipotent q.val * x.val) * g)
  simp only [map_mul, hlrat, mul_assoc]

include hf hlc in
private theorem continuous_borelWeylSection (g : E) (w : W) : Continuous (S g w) :=
  hf.comp ((continuous_const.mul (hlc.comp continuous_subtype_val)).mul continuous_const)

include hl in
omit [ContinuousMul E] in
private theorem borelWeylSection_plus_invariant {n : ℕ} (hn : 0 < n)
    (hcent : p.ker ≤ Subgroup.center E) (hpow : ∀ z ∈ p.ker, z ^ n = 1)
    (hlp : ∀ x, p (l x) = x.val)
    (hfu : ∀ {a b : ℕ} (h : a + b = r) (Y : AdelicBlockUnipotent K a b) (e : E),
      f (U.lift h Y * e) = f e)
    (g : E) (w : W) (y : WeylPlus (Adeles K) w⁻¹) (x : N) :
    S g w (weylPlusInclusion w⁻¹ y * x) = S g w x := by
  let P := s (permutation r K w⁻¹)
  change f (P * l (y.val * x.val) * g) = f (P * l x.val * g)
  rw [map_mul, show P * (l y.val * l x.val) * g =
    (P * l y.val * P⁻¹) * (P * l x.val * g) by group]
  have he := borelLift_weylPlus_conjugate U hn hcent hpow l hlp w⁻¹ y
  change P * l y.val * P⁻¹ = _ at he
  rw [he, invariant_borelLift_of_block U l hl f hfu]

include hμ hl in
omit [ContinuousMul E] in
private theorem borelWeylSection_coordinate_integral (g : E) (w : W)
    (hI : Integrable (fun y : WeylMinus (Adeles K) w⁻¹ => S g w (weylMinusInclusion w⁻¹ y))
      (patternAdeleMeasure K (weylMinusPattern w⁻¹) (weylMinusTransitive w⁻¹) μ)) :
    Integrable (borelIntertwiningIntegrand U w f g) (Measure.pi fun _ => μ) ∧
      (∫ y : WeylMinus (Adeles K) w⁻¹, S g w (weylMinusInclusion w⁻¹ y)
        ∂(patternAdeleMeasure K (weylMinusPattern w⁻¹) (weylMinusTransitive w⁻¹) μ)) =
        borelIntertwiningIntegral U μ w f g := by
  have := hμ.1
  let c := unitriangularPatternHomeomorph (R := Adeles K) (weylMinusPattern w⁻¹) (weylMinusTransitive w⁻¹)
  let reindex := MeasurableEquiv.piCongrLeft (fun _ : UnitriangularPatternEntry (weylMinusPattern w⁻¹) => Adeles K)
    (weylMinusEntryEquiv w⁻¹)
  let e := reindex.trans c.symm.toMeasurableEquiv
  have he : MeasurePreserving e (Measure.pi fun _ => μ)
      (patternAdeleMeasure K (weylMinusPattern w⁻¹) (weylMinusTransitive w⁻¹) μ) :=
    (show MeasurePreserving c.symm _ _ from ⟨c.symm.measurable, rfl⟩).comp
      (measurePreserving_piCongrLeft (fun _ => μ) (weylMinusEntryEquiv w⁻¹))
  have hcomp (Y : permutationInversions r w⁻¹ → Adeles K) :
      S g w (weylMinusInclusion w⁻¹ (e Y)) = borelIntertwiningIntegrand U w f g Y := by
    have hidx : reindex Y = Y ∘ (weylMinusEntryEquiv w⁻¹).symm := by
      funext i
      obtain ⟨j, rfl⟩ := (weylMinusEntryEquiv w⁻¹).surjective i
      simp only [reindex, MeasurableEquiv.piCongrLeft_apply_apply, Function.comp_apply, Equiv.symm_apply_apply]
    rw [borelIntertwiningIntegrand_eq_compatible U l hl, permGL_eq_permutation,
      ← map_inv, permutation_inv]
    change f (s (permutation r K w⁻¹) * l ((c.symm (reindex Y)).val) * g) = _
    rw [hidx]
    rfl
  have hi := he.integrable_comp_of_integrable hI
  have hEq := (he.integral_comp' (fun y => S g w (weylMinusInclusion w⁻¹ y))).symm
  refine ⟨?_, ?_⟩
  · have heq : (fun y => S g w (weylMinusInclusion w⁻¹ y)) ∘ e =
        borelIntertwiningIntegrand U w f g := funext hcomp
    rwa [heq] at hi
  · simpa only [borelIntertwiningIntegral, hcomp] using hEq

/-- On each compact subset of the cover, a single summable real function dominates the norms
of the Borel Eisenstein terms. -/
def HasSummableBorelMajorants (s : RationalGL K r →* E) (f : E → ℂ) : Prop :=
  ∀ C : Set E, IsCompact C → ∃ b : Q → ℝ, Summable b ∧
    ∀ (γ : Q) (e : E), e ∈ C → ‖f (s (Quotient.out γ) * e)‖ ≤ b γ

variable (habs : HasSummableBorelMajorants s f)

include hf habs in
omit [NumberField K] in
private theorem continuous_genuineEisensteinSeries_of_majorant [WeaklyLocallyCompactSpace E] :
    Continuous series := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨C, hC, hCx⟩ := exists_compact_mem_nhds x
  obtain ⟨b, hb, hbound⟩ := habs C hC
  have hc : ContinuousOn series C := continuousOn_tsum
    (fun γ => (hf.comp (continuous_const.mul continuous_id)).continuousOn) hb hbound
  exact (hc x (mem_of_mem_nhds hCx)).continuousAt hCx

include hμ hlc hlrat hfB habs in
private theorem borelWeylSection_periodization (g : E) :
    (∀ x ∈ D, series (l x.val * g) = ∑ w : W, ∑' q : WeylMinus K w⁻¹,
      S g w (weylMinusRational w⁻¹ K q * x)) ∧
    (∀ w : W, (∫⁻ x in D, ∑' q : WeylMinus K w⁻¹, ‖S g w (weylMinusRational w⁻¹ K q * x)‖ₑ
      ∂ν) ≠ ∞) := by
  obtain ⟨C, hC, hDC⟩ := patternAdeleDomain_subset_compact K (fullUpperPattern (r := r)) fullUpperTransitive
  let orbit : N → E := fun x => l x.val * g
  have hc : Continuous orbit := (hlc.comp continuous_subtype_val).mul continuous_const
  obtain ⟨b, hb, hbound⟩ := habs (orbit '' C) (hC.image hc)
  let e : (Σ w : W, WeylMinus K w⁻¹) ≃ Q := borelPatternBruhatCosets
  have hnorm (x : N) (hx : x ∈ D) (w : W) (q : WeylMinus K w⁻¹) :
      ‖S g w (weylMinusRational w⁻¹ K q * x)‖ ≤ b (e ⟨w, q⟩) := by
    rw [← borelWeylSection_term_eq l f hlrat hfB]
    exact hbound _ _ ⟨x, hDC hx, rfl⟩
  constructor
  · intro x hx
    let F : (Σ w : W, WeylMinus K w⁻¹) → ℂ :=
      fun z => S g z.1 (weylMinusRational z.1⁻¹ K z.2 * x)
    have hF : Summable F := (hb.comp_injective e.injective).of_norm_bounded fun z => hnorm x hx z.1 z.2
    have hsum : series (l x.val * g) = ∑' z, F z := by
      unfold genuineEisensteinSeries
      rw [← e.tsum_eq]
      exact tsum_congr fun z => borelWeylSection_term_eq l f hlrat hfB g z.1 z.2 x
    rw [hsum, hF.tsum_sigma, tsum_fintype]
  · intro w
    let m : WeylMinus K w⁻¹ → Q := fun q => e ⟨w, q⟩
    have hm : Function.Injective m := fun _ _ h => sigma_mk_injective (β := fun w : W => WeylMinus K w⁻¹) (e.injective h)
    have hb' : Summable (fun q => b (m q)) := hb.comp_injective hm
    have hle : (∫⁻ x in D, ∑' q : WeylMinus K w⁻¹, ‖S g w (weylMinusRational w⁻¹ K q * x)‖ₑ ∂ν) ≤
        ∫⁻ _ in D, ∑' q, ENNReal.ofReal (b (m q)) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_patternAdeleDomain K fullUpperPattern fullUpperTransitive)]
        with x hx
      exact ENNReal.tsum_le_tsum fun q => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hnorm x hx w q)
    refine ne_of_lt (hle.trans_lt ?_)
    rw [lintegral_const, Measure.restrict_apply_univ, patternAdeleMeasure_domain K _ _ μ hμ, mul_one]
    exact hb'.tsum_ofReal_lt_top

variable [CompactSpace (AdeleQuotient K)] [WeaklyLocallyCompactSpace E]

include hf hμ hl hlc hlrat hfB habs in
/-- The Borel constant term of an absolutely convergent Eisenstein series unfolds into the
sum of the integrable Weyl intertwining terms. The majorants are uniform on compact sets. -/
theorem borelConstantTerm_genuineEisensteinSeries {n : ℕ} (hn : 0 < n)
    (hcent : p.ker ≤ Subgroup.center E) (hpow : ∀ z ∈ p.ker, z ^ n = 1)
    (hlp : ∀ x, p (l x) = x.val)
    (hfu : ∀ {a b : ℕ} (h : a + b = r) (Y : AdelicBlockUnipotent K a b) (e : E),
      f (U.lift h Y * e) = f e) (g : E) :
    (∀ w : W, Integrable (borelIntertwiningIntegrand U w f g) (Measure.pi fun _ => μ)) ∧
    borelConstantTerm U series g = ∑ w : W, borelIntertwiningIntegral U μ w f g := by
  have hseri := continuous_genuineEisensteinSeries_of_majorant f hf habs
  have hrat (a : upperUnipotent r K) (x : E) : series (l (rationalUpperUnipotent a) * x) = series x := by
    rw [hlrat]
    exact genuineEisensteinSeries_rational_mul hfB a.val x
  obtain ⟨hperiod, hfin⟩ := borelWeylSection_periodization l f μ hμ hlc hlrat hfB habs g
  have hU (w : W) := borelWeylUnfolding K w⁻¹ μ hμ (S g w)
    (continuous_borelWeylSection l f hf hlc g w).measurable
    (borelWeylSection_plus_invariant U l f hl hn hcent hpow hlp hfu g w) (hfin w)
  have hcoord (w : W) := borelWeylSection_coordinate_integral U l f μ hμ hl g w (hU w).1
  refine ⟨fun w => (hcoord w).1, ?_⟩
  rw [borelConstantTerm_eq_patternIntegral U l series μ hμ hlc hseri hl hlrat hrat, borelPatternIntegral]
  let F (w : W) (x : N) : ℂ := ∑' q : WeylMinus K w⁻¹, S g w (weylMinusRational w⁻¹ K q * x)
  have hI (w : W) : IntegrableOn (F w) D ν := by
    have : Countable K := numberField_countable K
    have : Countable (WeylMinus K w⁻¹) :=
      (unitriangularPatternEquiv (R := K) (weylMinusPattern w⁻¹) (weylMinusTransitive w⁻¹)).injective.countable
    have hm : Measurable (F w) := Measurable.tsum fun q =>
      ((continuous_borelWeylSection l f hf hlc g w).comp (continuous_const.mul continuous_id)).measurable
    refine ⟨hm.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    exact (lintegral_mono fun _ => enorm_tsum_le_tsum_enorm).trans_lt (lt_top_iff_ne_top.mpr (hfin w))
  calc
    _ = ∫ x in D, ∑ w : W, F w x ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_patternAdeleDomain K fullUpperPattern fullUpperTransitive)]
        with x hx
      exact hperiod x hx
    _ = ∑ w : W, ∫ x in D, F w x ∂ν := integral_finsetSum _ fun w _ => hI w
    _ = _ := Finset.sum_congr rfl fun w _ => (hU w).2.trans (hcoord w).2

end Langlands.Covering.GenuineAutomorphic
