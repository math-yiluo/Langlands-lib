import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Maps.Proper.Basic

/-! # Restricted products of local tests and nonzero reference integrals -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Topology
open scoped RestrictedProduct Classical
namespace Langlands.KazhdanPatterson

variable {I : Type*} {R : I → Type*} [∀ i, TopologicalSpace (R i)]
    {U : ∀ i, Set (R i)} {C : Type*} [CommMonoidWithZero C]

/-- A family with value one on almost all levels defines a restricted product test. -/
def kpTraceRestrictedTest (U : ∀ i, Set (R i)) (f : ∀ i, R i → C)
    (x : Πʳ i, [R i, U i]) : C := ∏ᶠ i, f i (x i)

variable {f : ∀ i, R i → C} (hu : ∀ᶠ i in cofinite, ∀ x ∈ U i, f i x = 1)

include hu in
theorem kpTraceRestrictedTest.finite (x : Πʳ i, [R i, U i]) :
    (fun i => f i (x i)).HasFiniteMulSupport := by
  apply eventually_cofinite.mp
  filter_upwards [hu, x.eventually] with i hi hx
  exact hi _ hx

include hu in
theorem kpTraceRestrictedTest.continuous [TopologicalSpace C] [ContinuousMul C]
    (hf : ∀ i, Continuous (f i)) : Continuous (kpTraceRestrictedTest U f) := by
  apply RestrictedProduct.continuous_dom.mpr
  intro S hS
  have ht := eventually_cofinite.mp (hu.and (show ∀ᶠ i in cofinite, i ∈ S from le_principal_iff.mp hS))
  let T := ht.toFinset
  refine (continuous_finsetProd T fun i _ => (hf i).comp (RestrictedProduct.continuous_eval i)).congr ?_
  intro x
  symm
  apply finprod_eq_prod_of_mulSupport_subset
  intro i hi
  apply ht.mem_toFinset.mpr
  rintro ⟨hu',hs⟩
  exact hi (hu' _ (eventually_principal.mp x.eventually i hs))

/-- A box of compact sets, lying within the levels away from finitely many indices,
is compact in the restricted product topology. -/
theorem kpTraceRestrictedTest.compact_box (K : ∀ i, Set (R i)) (hK : ∀ i, IsCompact (K i))
    (hU : ∀ᶠ i in cofinite, K i ⊆ U i) :
    IsCompact {x : Πʳ i, [R i, U i] | ∀ i, x i ∈ K i} := by
  let S := {i | K i ⊆ U i}
  have hS : cofinite ≤ 𝓟 S := le_principal_iff.mpr hU
  let d : (∀ i, K i) → Πʳ i, [R i, U i]_[𝓟 S] := fun x =>
    ⟨fun i => x i, eventually_principal.mpr fun i hi => (show K i ⊆ U i from hi) (x i).property⟩
  have hd : Continuous d := RestrictedProduct.continuous_rng_of_principal.mpr
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
  letI : ∀ i, CompactSpace (K i) := fun i => isCompact_iff_compactSpace.mp (hK i)
  have hc := (RestrictedProduct.continuous_inclusion (R := R) (A := U) hS).comp hd
  convert isCompact_range hc using 1
  ext x
  constructor
  · intro hx
    exact ⟨fun i => ⟨x i, hx i⟩, rfl⟩
  · rintro ⟨y, rfl⟩ i
    exact (y i).property

include hu in
theorem kpTraceRestrictedTest.compact [∀ i, T2Space (R i)] [TopologicalSpace C]
    (hK : ∀ i, HasCompactSupport (f i)) (hU : ∀ᶠ i in cofinite, tsupport (f i) ⊆ U i) :
    HasCompactSupport (kpTraceRestrictedTest U f) := by
  apply HasCompactSupport.intro (compact_box _ (fun i => (hK i).isCompact) hU)
  intro x hx
  by_contra hn
  exact hx fun i => subset_tsupport (f i) (fun hi => hn (finprod_eq_zero _ i hi (finite hu x)))

/-- A proper pullback of a nonnegative reference product has nonzero complex integral
if all the local factors are nonzero at the coordinates of a single point. -/
theorem kpTraceRestrictedTest.reference [∀ i, T2Space (R i)]
    {Z : Type*} [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure Z) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]
    {p : Z → Πʳ i, [R i, U i]} (hp : IsProperMap p) {b : ∀ i, R i → ℝ}
    (hb : ∀ i, Continuous (b i)) (hK : ∀ i, HasCompactSupport (b i))
    (h1 : ∀ᶠ i in cofinite, ∀ x ∈ U i, b i x = 1) (hU : ∀ᶠ i in cofinite, tsupport (b i) ⊆ U i)
    (hn : ∀ i, ∀ x, 0 ≤ b i x) (z : Z) (hz : ∀ i, b i (p z i) ≠ 0) :
    ∃ B : Z → ℂ, Continuous B ∧ HasCompactSupport B ∧ (∫ y, B y ∂μ) ≠ 0 ∧
      ∀ y, B y = ∏ᶠ i, (b i (p y i) : ℂ) := by
  let F := kpTraceRestrictedTest U b ∘ p
  have hc : Continuous F := (continuous h1 hb).comp hp.continuous
  have hF : HasCompactSupport F := by
    apply HasCompactSupport.intro (hp.isCompact_preimage (compact h1 hK hU).isCompact)
    exact fun y hy => Classical.byContradiction fun h => hy (subset_tsupport _ h)
  have hpos : 0 < ∫ y, F y ∂μ := hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hF
    (fun y => finprod_nonneg fun i => hn i (p y i)) (x := z) (finprod_ne_zero hz)
  refine ⟨fun y => (F y : ℂ), Complex.continuous_ofReal.comp hc, ?_, ?_, fun y => ?_⟩
  · exact HasCompactSupport.intro hF.isCompact fun y hy => by
      rw [Complex.ofReal_eq_zero]
      exact Classical.byContradiction fun h => hy (subset_tsupport _ h)
  · rw [integral_complex_ofReal, Ne, Complex.ofReal_eq_zero]
    exact hpos.ne'
  · exact map_finprod Complex.ofRealHom (finite h1 (p y))

end Langlands.KazhdanPatterson
