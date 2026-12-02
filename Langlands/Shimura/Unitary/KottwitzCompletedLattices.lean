import Langlands.Shimura.Unitary.KottwitzIntegralSplit
import Langlands.Shimura.Unitary.PlaceTensorDecomposition
import Langlands.Global.AdelicFunctoriality.IntegralTensorEquiv

/-! # Basis lattices under decomposition over the places above a rational prime -/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Module Filter
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzUnramified

open Langlands.Global.AdelicFunctoriality

variable {K : Type*} [Field K] [NumberField K]

/-- Cofinite conditions upstairs hold at every place above almost every place downstairs. -/
theorem eventually_all_placesAbove {P : HeightOneSpectrum (𝓞 K) → Prop}
    (h : ∀ᶠ q in cofinite, P q) :
    ∀ᶠ p : HeightOneSpectrum (𝓞 ℚ) in cofinite, ∀ q : FinitePlacesAbove K p, P q.1 := by
  have hf := (eventually_cofinite.mp h).image (fun q => q.under (𝓞 ℚ))
  apply eventually_cofinite.mpr (hf.subset _)
  intro p hp
  push Not at hp
  obtain ⟨q, hq⟩ := hp
  exact ⟨q.1, hq, finitePlacesAbove_under p q⟩

private abbrev IntegerBasisIndex (K : Type*) [Field K] [NumberField K] :=
  Module.Free.ChooseBasisIndex ℤ (𝓞 K)

private def rationalIntegerBasis (K : Type*) [Field K] [NumberField K] :
    Basis (IntegerBasisIndex K) (𝓞 ℚ) (𝓞 K) :=
  (RingOfIntegers.basis K).algebraMapCoeffs (𝓞 ℚ) (by
    change Function.Bijective (Int.castRingHom (𝓞 ℚ))
    have h : (Int.castRingHom (𝓞 ℚ)) = Rat.ringOfIntegersEquiv.symm.toRingHom :=
      RingHom.ext_int _ _
    rw [h]
    exact Rat.ringOfIntegersEquiv.symm.bijective)

private theorem rationalIntegerBasis_apply (i : IntegerBasisIndex K) :
    rationalIntegerBasis K i = RingOfIntegers.basis K i := Basis.algebraMapCoeffs_apply _ _ _ i

variable (p : HeightOneSpectrum (𝓞 ℚ))

private theorem integral_comparison_iff (a : IntegerBasisIndex K → p.adicCompletion ℚ) :
    (∀ q : FinitePlacesAbove K p,
      integralTensorComparison K p
        (∑ j, RingOfIntegers.basis K j ⊗ₜ[𝓞 ℚ] a j) q ∈ q.1.adicCompletionIntegers K) ↔
      ∀ j, a j ∈ p.adicCompletionIntegers ℚ := by
  classical
  let e := TensorProduct.comm (𝓞 ℚ) (𝓞 K) (p.adicCompletion ℚ)
  let e₀ := TensorProduct.comm (𝓞 ℚ) (𝓞 K) (p.adicCompletionIntegers ℚ)
  let b := rationalIntegerBasis K
  constructor
  · intro h
    have hx : integralTensorComparison K p (∑ j, RingOfIntegers.basis K j ⊗ₜ[𝓞 ℚ] a j) ∈
        Set.pi Set.univ (fun q : FinitePlacesAbove K p =>
          (q.1.adicCompletionIntegers K : Set (q.1.adicCompletion K))) := fun q _ => h q
    rw [← (integralLocalTensorComparison ℚ K p).2.1] at hx
    obtain ⟨z, hz⟩ := hx
    have hsum : integralTensorInclusion K p z = ∑ j, RingOfIntegers.basis K j ⊗ₜ[𝓞 ℚ] a j :=
      (integralLocalTensorComparison ℚ K p).1.1 hz
    let c := (b.baseChange (p.adicCompletionIntegers ℚ)).repr (e₀ z)
    have hdecomp : z = ∑ j, RingOfIntegers.basis K j ⊗ₜ[𝓞 ℚ] c j := by
      apply e₀.injective
      simp only [map_sum, e₀, TensorProduct.comm_tmul]
      simpa only [c, b, Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        rationalIntegerBasis_apply, e₀] using
        ((b.baseChange (p.adicCompletionIntegers ℚ)).sum_repr (e₀ z)).symm
    rw [hdecomp, map_sum] at hsum
    simp only [integralTensorInclusion_tmul] at hsum
    have hcoords (j : IntegerBasisIndex K) :
        (c j : p.adicCompletion ℚ) = a j := by
      have he := congrArg e hsum
      simp only [e, map_sum, TensorProduct.comm_tmul] at he
      have repr_sum (d : IntegerBasisIndex K → p.adicCompletion ℚ) :
          (b.baseChange (p.adicCompletion ℚ)).repr
            (∑ i, d i ⊗ₜ[𝓞 ℚ] RingOfIntegers.basis K i) j = d j := by
        simpa only [b, Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
          rationalIntegerBasis_apply] using
          congrFun ((b.baseChange (p.adicCompletion ℚ)).repr_sum_self d) j
      simpa only [repr_sum] using congrArg (fun x => (b.baseChange (p.adicCompletion ℚ)).repr x j) he
    exact fun j => hcoords j ▸ (c j).2
  · intro h q
    have hz : (∑ j, RingOfIntegers.basis K j ⊗ₜ[𝓞 ℚ] a j) =
        integralTensorInclusion K p (∑ j, RingOfIntegers.basis K j ⊗ₜ[𝓞 ℚ]
          (⟨a j, h j⟩ : p.adicCompletionIntegers ℚ)) := by
      simp only [map_sum, integralTensorInclusion_tmul]
    have hx : integralTensorComparison K p (∑ j, RingOfIntegers.basis K j ⊗ₜ[𝓞 ℚ] a j) ∈
        Set.pi Set.univ (fun q : FinitePlacesAbove K p =>
          (q.1.adicCompletionIntegers K : Set (q.1.adicCompletion K))) := by
      rw [← (integralLocalTensorComparison ℚ K p).2.1, hz]
      exact ⟨_, rfl⟩
    exact hx q (Set.mem_univ _)

variable {A : Type*} [Ring A] [Algebra ℚ A] [Algebra K A] [IsScalarTower ℚ K A]
  {ι : Type*} (b : Basis ι K A)

private theorem completed_coordinate (x : p.adicCompletion ℚ ⊗[ℚ] A)
    (q : FinitePlacesAbove K p) (i : ι) :
    (b.baseChange (q.1.adicCompletion K)).repr (PlaceTensor.placeTensorEquiv p A x q) i =
      integralTensorComparison K p (∑ j, RingOfIntegers.basis K j ⊗ₜ[𝓞 ℚ]
        (((integralBasis K).smulTower b).baseChange (p.adicCompletion ℚ)).repr x (j, i)) q := by
  classical
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, Finsupp.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib,
      hx, hy]
  | tmul s x =>
    rw [PlaceTensor.placeTensorEquiv_tmul, Basis.baseChange_repr_tmul, Algebra.smul_def]
    simp only [Basis.baseChange_repr_tmul, Basis.smulTower_repr_mk, Algebra.smul_def, map_sum,
      Finset.sum_apply, integralTensorComparison_tmul]
    conv_lhs => rw [← (integralBasis K).sum_repr (b.repr x i)]
    simp only [map_sum, Finset.sum_mul, integralBasis_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply (𝓞 K) K,
      FiniteExtension.completionMap_coe]
    ring

/-- After decomposition over the places of `K`, a rational tower basis has integral
coordinates exactly when each factor has integral coordinates in the `K`-basis. -/
theorem integralCoordinates_iff_places (x : p.adicCompletion ℚ ⊗[ℚ] A) :
    (∀ i, (((integralBasis K).smulTower b).baseChange (p.adicCompletion ℚ)).repr x i ∈
      p.adicCompletionIntegers ℚ) ↔
      ∀ q : FinitePlacesAbove K p, HasIntegralCoordinates b q.1 (PlaceTensor.placeTensorEquiv p A x q) := by
  constructor
  · intro h q i
    rw [completed_coordinate p b]
    exact (integral_comparison_iff p _).mpr (fun j => h (j, i)) q
  · rintro h ⟨j, i⟩
    apply (integral_comparison_iff p _).mp _ j
    intro q
    rw [← completed_coordinate p b x q i]
    exact h q i

end Langlands.Shimura.KottwitzUnramified
