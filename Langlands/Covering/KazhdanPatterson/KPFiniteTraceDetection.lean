import Langlands.Covering.KazhdanPatterson.KPDensitySpectralReduction
import Langlands.Representation.Finite.CharacterCompletenessProof
import Langlands.Representation.Clifford.CoinductionDescent
import Langlands.Representation.MatrixCoefficient.NormRegularityProof

/-! # Tempered character detection through finite quotients -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis FiniteRep

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [T2Space E] [LocallyCompactSpace E] [TotallyDisconnectedSpace E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsHaarMeasure]
  (f : SchwartzBruhat E) {B : Type} [Group B] (q : E →* B) (hq : IsLocallyConstant q)

omit [IsTopologicalGroup E] [T2Space E] [LocallyCompactSpace E] [TotallyDisconnectedSpace E] in
private theorem integrable_mul_pullback (u : B → ℂ) (hl : IsLocallyConstant q) :
    Integrable (fun x => f x * u (q x)) μ :=
  (f.continuous.mul (hl.comp u).continuous).integrable_of_hasCompactSupport
    f.hasCompactSupport.mul_right

/-- Pair a test with a function pulled back from a discrete quotient. -/
def discreteQuotientPairing (hl : IsLocallyConstant q) : (B → ℂ) →ₗ[ℂ] ℂ where
  toFun u := ∫ x, f x * u (q x) ∂μ
  map_add' u v := by
    simp only [Pi.add_apply, mul_add]
    exact integral_add (integrable_mul_pullback μ f q u hl) (integrable_mul_pullback μ f q v hl)
  map_smul' c u := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_left_comm (f _) c]
    rw [integral_const_mul]

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

include hq in
theorem distribution_comp_discreteQuotient (π : Representation ℂ B V)
    (ha : IsAdmissible (π.comp q)) :
    Character.distribution μ (π.comp q) ha f = discreteQuotientPairing μ f q hq π.character := by
  let b := Module.finBasis ℂ V
  have tr (A : Module.End ℂ V) : LinearMap.trace ℂ V A = ∑ i, b.coord i (A (b i)) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
    simp only [LinearMap.toMatrix_apply, Matrix.diag_apply, Module.Basis.coord_apply]
  rw [Character.distribution_apply, FiniteRankEnd.trace_eq_ambient,
    Character.finiteRankIntegratedAction_coe, tr]
  have he : π.character = ∑ i, fun y => b.coord i (π y (b i)) := by
    ext y
    rw [Finset.sum_apply]
    exact tr (π y)
  rw [he, map_sum]
  exact Finset.sum_congr rfl fun i _ => Hecke.integratedAction_dual μ (π.comp q) ha.1 f (b i) (b.coord i)

omit [IsTopologicalGroup E] [T2Space E] [LocallyCompactSpace E] [TotallyDisconnectedSpace E]
  [MeasurableSpace E] [BorelSpace E] in
include hq in
theorem admissible_comp_discreteQuotient (π : Representation ℂ B V) :
    IsAdmissible (π.comp q) := by
  refine ⟨fun v => ⟨⟨q.ker, hq.isOpen_fiber 1⟩, ?_⟩, fun _ => inferInstance⟩
  intro x
  change π (q x.val) v = v
  rw [show q x.val = 1 from x.property, map_one, Module.End.one_apply]

variable [Finite B] [CompactSpace (E ⧸ Subgroup.center E)]

include hq in
theorem KPTemperedTraceVanishing.discreteQuotient (ht : KPTemperedTraceVanishing μ f)
    (hs : Function.Surjective q) (u : B → ℂ) (hu : ∀ g h : B, u (h * g * h⁻¹) = u g) :
    discreteQuotientPairing μ f q hq u = 0 := by
  classical
  let := Fintype.ofFinite B
  refine (show Submodule.span ℂ (Set.range fun a : IrreducibleClass B => character a.1) ≤
      LinearMap.ker (discreteQuotientPairing μ f q hq) from ?_)
    (CharacterCompleteness.mem_span_character u hu)
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  obtain ⟨W, hw, hi⟩ := a.2
  have ha := admissible_comp_discreteQuotient q hq W.ρ
  have hi' := (Clifford.isIrreducible_comp_iff_of_surjective q hs W.ρ).mpr hi
  change discreteQuotientPairing μ f q hq (character a.1) = 0
  rw [← hw, character_classOf]
  change discreteQuotientPairing μ f q hq (Representation.character W.ρ) = 0
  rw [← distribution_comp_discreteQuotient μ f q hq W.ρ ha]
  let Q := E ⧸ Subgroup.center E
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  apply ht W _ ha hi'
  intro ν _
  obtain ⟨χ, ⟨hl, hχ⟩, _⟩ := admissibleSchur_centralCharacter _ ha hi'
  have hn : ∀ z, ‖(χ z : ℂ)‖ = 1 := by
    intro z
    let : Representation.IsIrreducible (W.ρ.comp q) := hi'
    let : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ E) (Representation.asModule (W.ρ.comp q))
    obtain ⟨v, hv⟩ := exists_ne (0 : W)
    apply Complex.norm_eq_one_of_pow_eq_one _ (Nat.card_pos (α := B)).ne'
    have he := hχ (z ^ Nat.card B) v
    change W.ρ (q ((z : E) ^ Nat.card B)) v = _ at he
    rw [map_pow, pow_card_eq_one', map_one, Module.End.one_apply, map_pow, Units.val_pow_eq_pow_val] at he
    exact (smul_left_injective ℂ hv) (he.symm.trans (one_smul ℂ v).symm)
  let c : UnitaryCentralCharacter (W.ρ.comp q) := ⟨χ, hl.isOpen_fiber 1, hn, hχ⟩
  refine ⟨ha, c, fun ℓ v _ _ => ?_⟩
  exact (c.continuous_coefficientNorm ℓ v (ha.1 v)).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- A central point is detected when its image separates it from all nonzero
values of the test different from its own. -/
theorem KPTemperedTraceVanishing.eq_zero_of_finiteQuotient (hq : IsLocallyConstant q)
    (ht : KPTemperedTraceVanishing μ f) (hs : Function.Surjective q)
    (z : E) (hz : z ∈ Subgroup.center E)
    (hsep : ∀ x, f x ≠ 0 → q x = q z → f x = f z) : f z = 0 := by
  classical
  by_contra hn
  let u (g : B) : ℂ := if g = q z then 1 else 0
  have hu (g h : B) : u (h * g * h⁻¹) = u g := by
    obtain ⟨x, rfl⟩ := hs h
    have hc : q x * q z = q z * q x := by rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz x]
    have he : q x * g * (q x)⁻¹ = q z ↔ g = q z := by
      rw [mul_inv_eq_iff_eq_mul, ← hc, mul_right_inj]
    simp only [u, he]
  have h := ht.discreteQuotient μ f q hq hs u hu
  let U := Function.support f ∩ {x | q x = q z}
  have ho : IsOpen U := f.continuous.isOpen_support.inter (hq.isOpen_fiber _)
  have hm : 0 < μ.real U := ENNReal.toReal_pos
    (ho.measure_pos μ ⟨z, hn, rfl⟩).ne'
    (ne_of_lt ((measure_mono (Set.inter_subset_left ..)).trans_lt
      (Hecke.TestFunction.isCompact_support f).measure_lt_top))
  have he (x : E) : f x * u (q x) = U.indicator (fun _ => f z) x := by
    by_cases hx : f x = 0
    · simp [Set.indicator, U, Function.mem_support, hx]
    by_cases hq' : q x = q z
    · simp [Set.indicator, U, Function.mem_support, hq', u, hsep x hx hq', hn]
    simp [Set.indicator, U, hq', u]
  change (∫ x, f x * u (q x) ∂μ) = 0 at h
  simp_rw [he] at h
  rw [integral_indicator_const _ ho.measurableSet, Complex.real_smul] at h
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne') hn h

end Langlands.KazhdanPatterson
