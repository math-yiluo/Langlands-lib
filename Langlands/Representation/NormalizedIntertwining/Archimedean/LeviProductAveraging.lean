import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTensor
import Mathlib.MeasureTheory.Integral.Pi

/-! # Weighted product averages of Levi functions -/

noncomputable section

open MeasureTheory

namespace Langlands.NormalizedIntertwining.Archimedean.LeviTensor

open Langlands.GeneralLinear

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-- Products of factors in finite-dimensional block spaces span a finite-dimensional
space of Levi functions. -/
theorem finiteDimensional_leviSpan
    (V : ∀ i : Fin B.length, Submodule ℂ (GeneralLinear (B.size i) F → ℂ))
    [∀ i, FiniteDimensional ℂ (V i)] : FiniteDimensional ℂ (leviSpan V) := by
  classical
  let b (i : Fin B.length) := Module.finBasis ℂ (V i)
  let v (k : ∀ i, Fin (Module.finrank ℂ (V i))) : B.Levi F → ℂ :=
    prodFun fun i => (b i (k i)).val
  let W := Submodule.span ℂ (Set.range v)
  let : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  apply Submodule.finiteDimensional_of_le (S₂ := W)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, rfl⟩
  have hw (i : Fin B.length) (x : GeneralLinear (B.size i) F) :
      (w i).val x = ∑ j, (b i).repr (w i) j * (b i j).val x := by
    have h := congrArg (fun u : V i => u.val x) ((b i).sum_repr (w i))
    simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul] using h.symm
  have hprod : (prodFun fun i => (w i).val) =
      ∑ k, (∏ i, (b i).repr (w i) (k i)) • v k := by
    funext m
    simp only [v, prodFun, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [hw]
    rw [Fintype.prod_sum]
    simp only [Finset.prod_mul_distrib]
  rw [hprod]
  exact W.sum_mem fun k _ => W.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)

/-- The Levi function obtained by integrating right translates against a product weight. -/
def prodWeightAverage
    {K : Fin B.length → Type*} [∀ i, TopologicalSpace (K i)] [∀ i, MeasurableSpace (K i)]
    (ν : ∀ i, Measure (K i)) [∀ i, IsFiniteMeasure (ν i)]
    (c : ∀ i, C(K i, ℂ)) (k : ∀ i, K i → GeneralLinear (B.size i) F)
    (a : B.Levi F) (φ : B.Levi F → ℂ) : B.Levi F → ℂ :=
  fun m => ∫ q, (∏ i, c i (q i)) * φ (m * (fun i => k i (q i)) * a) ∂(Measure.pi ν)

/-- A product of block averaging operations maps the Levi span of the source spaces
into the Levi span of the target spaces. -/
theorem integral_prodWeight_mem_leviSpan
    {K : Fin B.length → Type*} [∀ i, TopologicalSpace (K i)] [∀ i, CompactSpace (K i)]
    [∀ i, MeasurableSpace (K i)] [OpensMeasurableSpace (∀ i, K i)]
    (ν : ∀ i, Measure (K i)) [∀ i, IsFiniteMeasure (ν i)]
    (c : ∀ i, C(K i, ℂ)) (k : ∀ i, K i → GeneralLinear (B.size i) F)
    (hk : ∀ i, Continuous (k i)) (a : B.Levi F)
    {U V : ∀ i : Fin B.length, Submodule ℂ (GeneralLinear (B.size i) F → ℂ)}
    (hU : ∀ i w, w ∈ U i → Continuous w)
    (hblock : ∀ i w, w ∈ U i →
      (fun m => ∫ q, c i q * w (m * k i q * a i) ∂(ν i)) ∈ V i)
    {φ : B.Levi F → ℂ} (hφ : φ ∈ leviSpan U) :
    prodWeightAverage ν c k a φ ∈ leviSpan V := by
  let w (q : ∀ i, K i) := ∏ i, c i (q i)
  let l (q : ∀ i, K i) : B.Levi F := fun i => k i (q i)
  let A (ψ : B.Levi F → ℂ) (m : B.Levi F) :=
    ∫ q, w q * ψ (m * l q * a) ∂(Measure.pi ν)
  have hw : Continuous w := continuous_finsetProd _ fun i _ =>
    (c i).continuous.comp (continuous_apply i)
  have hl : Continuous l := continuous_pi fun i => (hk i).comp (continuous_apply i)
  have hInt {ψ : B.Levi F → ℂ} (hψ : Continuous ψ) (m : B.Levi F) :
      Integrable (fun q => w q * ψ (m * l q * a)) (Measure.pi ν) := by
    have hcont : Continuous fun q => w q * ψ (m * l q * a) :=
      hw.mul (hψ.comp ((continuous_const.mul hl).mul continuous_const))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change A φ ∈ leviSpan V
  suffices Continuous φ ∧ A φ ∈ leviSpan V from this.2
  refine leviSpan_induction (p := fun ψ => Continuous ψ ∧ A ψ ∈ leviSpan V) ?_ ?_ ?_ ?_ hφ
  · intro v hv
    refine ⟨continuous_finsetProd _ fun i _ => (hU i _ (hv i)).comp (continuous_apply i), ?_⟩
    have heq : A (prodFun v) =
        prodFun (fun i m => ∫ q, c i q * v i (m * k i q * a i) ∂(ν i)) := by
      funext m
      change (∫ q, (∏ i, c i (q i)) * ∏ i, v i (m i * k i (q i) * a i)
        ∂(Measure.pi ν)) = _
      simp_rw [← Finset.prod_mul_distrib]
      exact integral_fintype_prod_eq_prod
        (fun i q => c i q * v i (m i * k i q * a i)) (μ := ν)
    rw [heq]
    exact prodFun_mem_leviSpan fun i => hblock i _ (hv i)
  · refine ⟨continuous_const, ?_⟩
    have heq : A 0 = 0 := by
      funext m
      simp [A]
    rw [heq]
    exact (leviSpan V).zero_mem
  · intro u v hu hv
    refine ⟨hu.1.add hv.1, ?_⟩
    have heq : A (u + v) = A u + A v := by
      funext m
      simp only [A, Pi.add_apply, mul_add, integral_add (hInt hu.1 m) (hInt hv.1 m)]
    rw [heq]
    exact (leviSpan V).add_mem hu.2 hv.2
  · intro z v hv
    refine ⟨hv.1.const_smul z, ?_⟩
    have heq : A (z • v) = z • A v := by
      funext m
      simp only [A, Pi.smul_apply, smul_eq_mul, mul_left_comm (w _), integral_const_mul]
    rw [heq]
    exact (leviSpan V).smul_mem _ hv.2

end Langlands.NormalizedIntertwining.Archimedean.LeviTensor
