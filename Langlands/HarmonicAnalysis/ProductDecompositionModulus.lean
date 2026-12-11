import Langlands.HarmonicAnalysis.TriangularHaarModulus
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Haar moduli along a product decomposition

Let `N` be a unimodular locally compact group with closed subgroups `A` and `B` such that
`(a, b) ↦ a b⁻¹` is a homeomorphism `A × B ≃ N`. A topological automorphism of `N` that
preserves `A` and `B` scales Haar measure on `N` by the product of the factors by which its
restrictions scale Haar measure on `A` and on `B`.
-/

noncomputable section

namespace Langlands.HarmonicAnalysis

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

section ProdAutomorphism

variable {A B : Type*} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]

/-- The product of two topological group automorphisms, acting coordinatewise on `A × B`. -/
def prodAutomorphism (a : A ≃ₜ* A) (b : B ≃ₜ* B) : (A × B) ≃ₜ* (A × B) where
  toFun x := (a x.1, b x.2)
  invFun x := (a.symm x.1, b.symm x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by simp
  continuous_toFun :=
    (a.continuous.comp continuous_fst).prodMk (b.continuous.comp continuous_snd)
  continuous_invFun :=
    (a.symm.continuous.comp continuous_fst).prodMk (b.symm.continuous.comp continuous_snd)

@[simp] theorem prodAutomorphism_apply (a : A ≃ₜ* A) (b : B ≃ₜ* B) (x : A × B) :
    prodAutomorphism a b x = (a x.1, b x.2) := rfl

variable [IsTopologicalGroup A] [IsTopologicalGroup B] [LocallyCompactSpace A]
  [LocallyCompactSpace B] [T2Space A] [T2Space B] [SecondCountableTopology A]
  [SecondCountableTopology B] [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B]
  [BorelSpace B]

/-- The Haar modulus of a product automorphism is the product of the Haar moduli. -/
theorem mulEquivHaarChar_prodAutomorphism (a : A ≃ₜ* A) (b : B ≃ₜ* B) :
    mulEquivHaarChar (prodAutomorphism a b) = mulEquivHaarChar a * mulEquivHaarChar b := by
  let μA : Measure A := haar
  let μB : Measure B := haar
  let μ : Measure (A × B) := μA.prod μB
  have : IsHaarMeasure μ := inferInstance
  have : μ.Regular := inferInstance
  apply mulEquivHaarChar_eq_of_smul_map μ
  have ha := mulEquivHaarChar_smul_map μA a
  have hb := mulEquivHaarChar_smul_map μB b
  have hmap : μ.map (prodAutomorphism a b) = (μA.map a).prod (μB.map b) :=
    (map_prod_map μA μB a.continuous.measurable b.continuous.measurable).symm
  rw [hmap]
  calc (mulEquivHaarChar a * mulEquivHaarChar b) • (μA.map a).prod (μB.map b)
      = (mulEquivHaarChar a • μA.map a).prod (mulEquivHaarChar b • μB.map b) := by
        rw [prod_smul_left, Measure.prod_smul_right, smul_smul]
    _ = μ := by rw [ha, hb]

end ProdAutomorphism

section Decomposition

variable {N : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
  [LocallyCompactSpace N] [T2Space N] [SecondCountableTopology N] [MeasurableSpace N]
  [BorelSpace N] {A B : Subgroup N} [LocallyCompactSpace A] [LocallyCompactSpace B]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]

/-- **Haar moduli along a product decomposition.** Let `N` be unimodular, and let
`(a, b) ↦ a b⁻¹` be a homeomorphism `e : A × B ≃ N` for subgroups `A`, `B`. If a topological
automorphism `α` of `N` restricts to `αA` on `A` and to `αB` on `B`, then the Haar modulus of
`α` is the product of those of `αA` and `αB`. -/
theorem mulEquivHaarChar_eq_mul_of_decomposition
    (hN : IsMulRightInvariant (haar : Measure N))
    (e : A × B ≃ₜ N) (he : ∀ x, e x = (x.1 : N) * (x.2 : N)⁻¹)
    (α : N ≃ₜ* N) (αA : A ≃ₜ* A) (αB : B ≃ₜ* B)
    (hαA : ∀ a, (αA a : N) = α a) (hαB : ∀ b, (αB b : N) = α b) :
    mulEquivHaarChar α = mulEquivHaarChar αA * mulEquivHaarChar αB := by
  have : SecondCountableTopology A := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology B := TopologicalSpace.Subtype.secondCountableTopology _
  have : BorelSpace (A × B) := Prod.borelSpace
  have : MeasurableMul A := ContinuousMul.measurableMul
  have : MeasurableMul B := ContinuousMul.measurableMul
  let μ : Measure N := haar
  let ν : Measure (A × B) := μ.map e.symm
  have hes : Measurable e.symm := e.symm.continuous.measurable
  have hleft (g : A × B) (x : N) :
      e.symm ((g.1 : N) * x * (g.2 : N)⁻¹) = g * e.symm x := by
    apply e.injective
    rw [e.apply_symm_apply, he]
    conv_lhs => rw [← e.apply_symm_apply x, he]
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, mul_inv_rev, mul_assoc]
  have hinv : IsMulLeftInvariant ν := by
    refine ⟨fun g => ?_⟩
    change (μ.map e.symm).map (g * ·) = μ.map e.symm
    rw [map_map (measurable_const_mul g) hes]
    have hcomp : ((g * ·) ∘ e.symm) = e.symm ∘ (fun x => (g.1 : N) * x * (g.2 : N)⁻¹) :=
      funext fun x => (hleft g x).symm
    rw [hcomp, ← map_map hes (by fun_prop)]
    have hmu : μ.map (fun x => (g.1 : N) * x * (g.2 : N)⁻¹) = μ := by
      have h1 : (fun x => (g.1 : N) * x * (g.2 : N)⁻¹) =
          (· * (g.2 : N)⁻¹) ∘ ((g.1 : N) * ·) := rfl
      rw [h1, ← map_map (measurable_mul_const _) (measurable_const_mul _),
        map_mul_left_eq_self, map_mul_right_eq_self]
    rw [hmu]
  have : IsFiniteMeasureOnCompacts ν := IsFiniteMeasureOnCompacts.map μ e.symm
  have : IsOpenPosMeasure ν := e.symm.continuous.isOpenPosMeasure_map e.symm.surjective
  have : IsHaarMeasure ν := { }
  have : ν.Regular := inferInstance
  have hprod : mulEquivHaarChar (prodAutomorphism αA αB) = mulEquivHaarChar α := by
    apply mulEquivHaarChar_eq_of_smul_map ν
    have hcoord : (prodAutomorphism αA αB) ∘ e.symm = e.symm ∘ α := by
      funext x
      apply e.injective
      simp only [Function.comp_apply, e.apply_symm_apply, he, prodAutomorphism_apply, hαA, hαB]
      conv_rhs => rw [← e.apply_symm_apply x, he]
      rw [map_mul, map_inv]
    change mulEquivHaarChar α • (μ.map e.symm).map (prodAutomorphism αA αB) = μ.map e.symm
    have hpm : Measurable (prodAutomorphism αA αB) :=
      (prodAutomorphism αA αB).continuous.measurable
    have ham : Measurable α := α.continuous.measurable
    rw [map_map hpm hes, hcoord, ← map_map hes ham, ← Measure.map_smul,
      mulEquivHaarChar_smul_map μ α]
    exact hes.aemeasurable
  rw [← hprod, mulEquivHaarChar_prodAutomorphism]

end Decomposition

end Langlands.HarmonicAnalysis
