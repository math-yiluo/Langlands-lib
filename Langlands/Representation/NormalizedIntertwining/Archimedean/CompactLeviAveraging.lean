import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactChartExtension
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviGridAverage
import Langlands.Representation.NormalizedIntertwining.Archimedean.SliceKFinite
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Averaging finite Levi tensor orbits -/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

private theorem exists_blockCompactOrbit_expansion {n : ℕ} (π : Block F n) (v : π.KFinite) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → unitaryCompact F n → ℂ) (e : ι → π.KFinite),
      (∀ j, Continuous (c j)) ∧ ∀ q : unitaryCompact F n,
        (fun m => v.val (m * (q⁻¹).val)) =
          ∑ j, c j q • (e j : Langlands.GeneralLinear n F → ℂ) := by
  let R := Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F)
  let W := Submodule.span ℂ (Set.range fun q : unitaryCompact F n => R q.val v.val)
  have : FiniteDimensional ℂ W := (mem_kFiniteVectors_iff _ _ _).mp v.2.2
  have hW : W ≤ π.KFinite := Submodule.span_le.mpr (by
    rintro _ ⟨q, rfl⟩
    exact rightTranslation_mem_kFiniteFunctions π.space _
      (fun a _ => π.translate a) v.2 q.2)
  obtain ⟨ι, hι, x, e, he, hexp⟩ := RealLeviProducts.exists_interp W
  refine ⟨ι, hι, fun j q => v.val (x j * (q⁻¹).val), fun j => ⟨e j, hW (he j)⟩,
    fun j => ?_, fun q => ?_⟩
  · exact (π.smooth v.val v.2.1).continuous.comp
      (continuous_const.mul (continuous_subtype_val.comp continuous_inv))
  · exact hexp _ (Submodule.subset_span ⟨q⁻¹, rfl⟩)

variable (π : Blocks F B)

private abbrev CompactLevi (F : Type) [RCLike F] (B : BlockShape N) :=
  ∀ i : Fin B.length, unitaryCompact F (B.size i)

/-- The inverse compact Levi translate of a pure tensor of compact-finite block functions. -/
def inverseCompactLeviTranslate (v : ∀ i, (π i).KFinite) (q : CompactLevi F B) : B.Levi F → ℂ :=
  fun m => kFiniteProduct π v (m * (compactLeviPoint B q)⁻¹)

private theorem exists_compactLeviOrbit_expansion (v : ∀ i, (π i).KFinite) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → CompactLevi F B → ℂ) (e : ι → B.Levi F → ℂ),
      (∀ j, Continuous (c j)) ∧ (∀ j, e j ∈ kFiniteLeviProduct π) ∧
      ∀ q, inverseCompactLeviTranslate π v q = ∑ j, c j q • e j := by
  classical
  choose ι hι c e hc he using fun i => exists_blockCompactOrbit_expansion (π i) (v i)
  let : ∀ i, Fintype (ι i) := hι
  refine ⟨(∀ i, ι i), inferInstance, fun j q => ∏ i, c i (j i) (q i),
    fun j => kFiniteProduct π (fun i => e i (j i)), ?_,
    fun j => Submodule.subset_span ⟨_, rfl⟩, fun q => ?_⟩
  · intro j
    exact continuous_finsetProd _ fun i _ => (hc i (j i)).comp (continuous_apply i)
  · funext m
    simp only [inverseCompactLeviTranslate, compactLeviPoint, kFiniteProduct, Pi.mul_apply, Pi.inv_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
    calc
      _ = ∏ i, ∑ j, c i j (q i) * (e i j).val (m i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Subgroup.coe_inv] using
          congrFun (he i (q i)) (m i)
      _ = _ := Fintype.prod_sum (fun i j => c i j (q i) * (e i j).val (m i))

/-- Every inverse compact Levi translate lies in the span of the compact-finite pure tensors. -/
theorem inverseCompactLeviTranslate_mem (v : ∀ i, (π i).KFinite) (q : CompactLevi F B) :
    inverseCompactLeviTranslate π v q ∈ kFiniteLeviProduct π := by
  obtain ⟨ι, _, c, e, _, he, hexp⟩ := exists_compactLeviOrbit_expansion π v
  rw [hexp]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (he j)

variable {π} [MeasurableSpace (CompactLevi F B)] [OpensMeasurableSpace (CompactLevi F B)]
  (ν : Measure (CompactLevi F B)) [IsFiniteMeasureOnCompacts ν]

/-- Averaging the rank-one maps determined by the compact Levi translates of a pure
  tensor gives a linear map into the compact-finite Levi product. Every linear functional
  on Levi functions evaluates that map by the corresponding scalar integral. -/
theorem exists_compactLevi_average
    (H : (B.Levi F → ℂ) →ₗ⋆[ℂ] (B.Levi F → ℂ) →ₗ[ℂ] ℂ)
    (v : ∀ i, (π i).KFinite) :
    ∃ A : (B.Levi F → ℂ) →ₗ[ℂ] (B.Levi F → ℂ),
      (∀ a, A a ∈ kFiniteLeviProduct π) ∧
      (∀ a (L : (B.Levi F → ℂ) →ₗ[ℂ] ℂ),
        L (A a) = ∫ q, star (H a (inverseCompactLeviTranslate π v q)) *
          L (inverseCompactLeviTranslate π v q) ∂ν) ∧
      ∀ L : (B.Levi F → ℂ) →ₗ[ℂ] ℂ, Continuous fun q => L (inverseCompactLeviTranslate π v q) := by
  let (i : Fin B.length) : CompactSpace (unitaryCompact F (B.size i)) :=
    compactSpace_unitaryCompact_rclike (B.size i)
  obtain ⟨ι, _, c, e, hc, he, hexp⟩ := exists_compactLeviOrbit_expansion π v
  have hCont (L : (B.Levi F → ℂ) →ₗ[ℂ] ℂ) :
      Continuous fun q => L (inverseCompactLeviTranslate π v q) := by
    simp_rw [hexp, map_sum, map_smul, smul_eq_mul]
    exact continuous_finsetSum _ fun j _ => (hc j).mul continuous_const
  let b (a : B.Levi F → ℂ) (q : CompactLevi F B) :=
    star (H a (inverseCompactLeviTranslate π v q))
  have hI (a : B.Levi F → ℂ) (j : ι) :
      Integrable (fun q => b a q * c j q) ν :=
    ((hCont (H a)).star.mul (hc j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hAdd (a a' : B.Levi F → ℂ) (q : CompactLevi F B) : b (a + a') q = b a q + b a' q := by
    simp only [b, map_add, LinearMap.add_apply, star_add]
  have hSmul (z : ℂ) (a : B.Levi F → ℂ) (q : CompactLevi F B) : b (z • a) q = z * b a q := by
    simp only [b, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply, star_mul,
      star_star]
    exact mul_comm _ _
  let A : (B.Levi F → ℂ) →ₗ[ℂ] (B.Levi F → ℂ) :=
    { toFun := fun a => ∑ j, (∫ q, b a q * c j q ∂ν) • e j
      map_add' := by
        intro a a'
        simp only [hAdd, add_mul, integral_add (hI a _) (hI a' _), add_smul,
          Finset.sum_add_distrib]
      map_smul' := by
        intro z a
        simp only [hSmul, mul_assoc, integral_const_mul, mul_smul, Finset.smul_sum,
          RingHom.id_apply] }
  refine ⟨A, fun a => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (he j), ?_, hCont⟩
  intro a L
  change L (∑ j, (∫ q, b a q * c j q ∂ν) • e j) =
    ∫ q, b a q * L (inverseCompactLeviTranslate π v q) ∂ν
  simp_rw [hexp, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ =>
    (hI a j).mul_const (L (e j)) |>.congr (Filter.Eventually.of_forall fun _ => mul_assoc _ _ _)]
  simp_rw [← mul_assoc, integral_mul_const]

end Langlands.NormalizedIntertwining.Archimedean
