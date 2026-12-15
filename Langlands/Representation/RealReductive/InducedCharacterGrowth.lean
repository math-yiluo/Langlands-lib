import Langlands.Representation.RealReductive.CayleyAdjacentCharacters
import Langlands.Representation.RealReductive.NormOneRegularCharacterProof
import Langlands.Representation.RealReductive.TemperedCharacterBasicInequalityProof
import Langlands.Representation.RealReductive.DiscreteSeriesRayGrowth

/-! # Polynomial Weyl bounds for basic imaginary induction -/
noncomputable section
set_option autoImplicit false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Filter
open scoped Classical ContDiff Manifold Topology
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v w i
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

namespace RealReductiveGroup
variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- A sum with multiplicity on the regular locus, using the trivial split character. -/
def IsFiniteTemperedCharacterSum (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) (Θ : R.zeroGroup → ℂ) : Prop :=
  ∃ (n : ℕ) (τ : Fin n → HilbertRepresentation.{v,w} G) (θ : Fin n → R.zeroGroup → ℂ),
    (∀ j, (τ j).IsIrreducible ∧ IsTempered R (τ j) μ ∧
      IsRegularCharacterFunction (R := R) (τ j) 1 μ (θ j)) ∧
    ∀ x : R.zeroGroup, R.IsRegular (x : G) → Θ x = ∑ j, θ j x

set_option maxHeartbeats 800000 in
theorem IsFiniteTemperedCharacterSum.hasPolynomialWeylBound
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
    (h : R.IsFiniteTemperedCharacterSum μ Θ) (hI : R.IsInnerType) (h₀ : R.zeroGroup = ⊤) :
    R.HasPolynomialWeylBound (Θ ∘ (R.fullSliceEquiv h₀).symm) := by
  obtain ⟨n, τ, θ, ht, he⟩ := h
  choose C d hC hd hb using fun j => temperedCharacterBasicInequality R hI h₀ μ inferInstance
    (τ j) (θ j) (ht j).1 (ht j).2.1 (ht j).2.2
  let N := ∑ j, ⌈d j⌉₊
  refine ⟨∑ j, C j, N, Finset.sum_nonneg (fun j _ => hC j), fun g hg => ?_⟩
  let x := (R.fullSliceEquiv h₀).symm g
  rw [Function.comp_apply, he x hg, Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => (hb j x hg).trans (mul_le_mul_of_nonneg_left ?_ (hC j))
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (R.cartanLength_nonneg g))
    ((Nat.le_ceil (d j)).trans (Nat.cast_le.mpr ?_))
  exact Finset.single_le_sum (f := fun k => ⌈d k⌉₊) (fun k _ => Nat.zero_le _) (Finset.mem_univ j)

end RealReductiveGroup

namespace ParabolicPair
variable (Q : ParabolicPair R) [MeasurableSpace G] [BorelSpace G]

set_option maxHeartbeats 1200000 in
theorem isFiniteTemperedCharacterSum_of_basic (hR : R.IsConnectedRealPoints)
    (h₀ : R.zeroGroup = ⊤) {δ : HilbertRepresentation.{v,i} Q.zeroLeviSubgroup}
    {ν : Q.ComplexDual} (hd : Q.IsBasicData δ ν)
    (hν : ∀ H : Q.splitPart,
      (∀ X : R.lieSplitComponent, traceForm (H : 𝔸) (X.val : 𝔸) = 0) → (ν H).re = 0)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction (R := R) (Q.normalizedInduction δ ν) 1 μ Θ) :
    RealReductiveGroup.IsFiniteTemperedCharacterSum.{u,v,max v i} R μ Θ := by
  have hI := connectedRealPointsInnerType 𝔸 G R hR
  have hχ : HasSplitCharacter R (Q.normalizedInduction δ ν) (1 : R.splitComponent →* ℂˣ)⁻¹ := by
    intro a x
    rw [R.splitComponent_coe_eq_one h₀ hI a, map_one]
    simp
  obtain ⟨n,τ,_,θ,_,_,_,ht,hSum⟩ := Q.exists_temperedRegularCharacterSum hR
    (basicImaginaryTempered R) harishChandraRegularCharacter δ ν hd hν 1 continuous_const μ hχ
  exact ⟨n,τ,θ,fun j => ⟨(ht j).1, (ht j).2.1, (ht j).2.2.2⟩,
    fun _ hx => (normOneRegularCharacter h₀ hI μ inferInstance _ 1).1 _ _ hΘ hSum hx⟩

end ParabolicPair
end Langlands.RealReductive
