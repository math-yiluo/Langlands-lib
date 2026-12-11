import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Langlands.HarmonicAnalysis.FiniteProductMeasureScaling
import Langlands.HarmonicAnalysis.TriangularTranslationProof
import Langlands.HarmonicAnalysis.TriangularHaarModulus

/-!
# Haar modulus through graded triangular coordinates

A locally compact group `H` homeomorphic to a locally compact additive group `V`, in such a
way that left translations become triangular translations for a grading
`V ≃ₜ+ ∀ i, X i`, carries the transported additive Haar measure of `V` as a left Haar
measure. An automorphism of `H` that corresponds to an additive automorphism `A` of `V` then
has the Haar modulus of `A`. The second part computes the Haar modulus of an additive
automorphism acting coordinatewise on a finite product, and on a product of two factors.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

namespace Langlands.HarmonicAnalysis

section Graded

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
  {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [LocallyCompactSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
  {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, AddCommGroup (X i)]
  [∀ i, TopologicalSpace (X i)] [∀ i, IsTopologicalAddGroup (X i)]
  [∀ i, LocallyCompactSpace (X i)] [∀ i, SecondCountableTopology (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]

/-- **Haar modulus through graded triangular coordinates.** Let `Φ : H ≃ₜ V` identify a
locally compact group with a locally compact additive group, and let `e : V ≃ₜ+ ∀ i, X i`
grade `V`. Suppose that in these coordinates every left translation of `H` is a triangular
translation: the change of the `i`-th graded component depends only on the components of
smaller rank. If an automorphism `ψ` of `H` corresponds to an additive automorphism `A` of
`V`, then `ψ` and `A` have the same Haar modulus. -/
theorem mulEquivHaarChar_eq_addEquivAddHaarChar_of_triangular
    (e : V ≃ₜ+ (∀ i, X i)) (rank : ι → ℕ) (Φ : H ≃ₜ V)
    (htri : ∀ (g : H) (i : ι) (v w : V), (∀ j, rank j < rank i → e v j = e w j) →
      e (Φ (g * Φ.symm v)) i - e v i = e (Φ (g * Φ.symm w)) i - e w i)
    (ψ : H ≃ₜ* H) (A : V ≃ₜ+ V) (hψ : ∀ h, Φ (ψ h) = A (Φ h)) :
    mulEquivHaarChar ψ = addEquivAddHaarChar A := by
  classical
  have : BorelSpace (∀ i, X i) := Pi.borelSpace
  let ν (i : ι) : Measure (X i) := Measure.addHaar
  let π : Measure (∀ i, X i) := Measure.pi ν
  have : π.IsAddHaarMeasure := by
    change (Measure.pi fun i => (Measure.addHaar : Measure (X i))).IsAddHaarMeasure
    infer_instance
  let lamV : Measure V := π.map e.symm
  have : lamV.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map π
  have : lamV.Regular := inferInstance
  have he : Measurable e := e.continuous.measurable
  have hes : Measurable e.symm := e.symm.continuous.measurable
  have hΦ : Measurable Φ := Φ.continuous.measurable
  have hΦs : Measurable Φ.symm := Φ.symm.continuous.measurable
  -- every left translation preserves the transported measure on `V`
  have htrans : ∀ g : H, MeasurePreserving (fun v => Φ (g * Φ.symm v)) lamV lamV := by
    intro g
    let T : V → V := fun v => Φ (g * Φ.symm v)
    have hT : Measurable T := hΦ.comp ((measurable_const_mul g).comp hΦs)
    let f : (∀ i, X i) → ∀ i, X i := fun x i => e (T (e.symm x)) i - x i
    have hf : Measurable f := by
      refine measurable_pi_iff.mpr fun i => ?_
      exact ((measurable_pi_apply i).comp (he.comp (hT.comp hes))).sub (measurable_pi_apply i)
    have hdep : ∀ (i : ι) (x y : ∀ j, X j),
        (∀ j, rank j < rank i → x j = y j) → f x i = f y i := by
      intro i x y hxy
      have h := htri g i (e.symm x) (e.symm y) (by
        intro j hj
        rw [e.apply_symm_apply, e.apply_symm_apply]
        exact hxy j hj)
      simpa only [f, T, e.apply_symm_apply] using h
    have hS := finiteTriangularTranslation ι X ν rank f hf hdep
    have hSeq : (fun x i => f x i + x i) = fun x => e (T (e.symm x)) := by
      funext x i
      simp only [f, sub_add_cancel]
    rw [hSeq] at hS
    refine ⟨hT, ?_⟩
    have hcomp : T = e.symm ∘ (fun x => e (T (e.symm x))) ∘ e := by
      funext v
      simp only [Function.comp_apply, e.symm_apply_apply]
    change Measure.map T (π.map e.symm) = π.map e.symm
    rw [Measure.map_map hT hes]
    have hcomp' : T ∘ e.symm = e.symm ∘ fun x => e (T (e.symm x)) := by
      funext x
      simp only [Function.comp_apply, e.symm_apply_apply]
    rw [hcomp', ← Measure.map_map hes hS.measurable, hS.map_eq]
  let μ : Measure H := lamV.map Φ.symm
  have hinv : IsMulLeftInvariant μ := by
    constructor
    intro g
    have hcomp : (fun x => g * x) ∘ Φ.symm = Φ.symm ∘ fun v => Φ (g * Φ.symm v) := by
      funext v
      simp
    change Measure.map (fun x => g * x) (lamV.map Φ.symm) = lamV.map Φ.symm
    rw [Measure.map_map (measurable_const_mul g) hΦs, hcomp,
      ← Measure.map_map hΦs (htrans g).measurable, (htrans g).map_eq]
  have hfin : IsFiniteMeasureOnCompacts μ := IsFiniteMeasureOnCompacts.map lamV Φ.symm
  have hopen : IsOpenPosMeasure μ := Φ.symm.continuous.isOpenPosMeasure_map Φ.symm.surjective
  have hHaar : IsHaarMeasure μ := { }
  have : SecondCountableTopology H := Φ.isEmbedding.secondCountableTopology
  have hreg : Regular μ := by
    obtain ⟨K⟩ : Nonempty (TopologicalSpace.PositiveCompacts H) := inferInstance
    exact regular_of_isMulLeftInvariant K.isCompact K.interior_nonempty
      K.isCompact.measure_lt_top.ne
  apply mulEquivHaarChar_eq_of_smul_map μ ψ
  have hψm : Measurable ψ := ψ.continuous.measurable
  have hAm : Measurable A := A.continuous.measurable
  have hψcoord : ψ ∘ Φ.symm = Φ.symm ∘ A := by
    funext v
    apply Φ.injective
    simp [hψ]
  change addEquivAddHaarChar A • Measure.map ψ (lamV.map Φ.symm) = lamV.map Φ.symm
  rw [Measure.map_map hψm hΦs, hψcoord, ← Measure.map_map hΦs hAm,
    ← Measure.map_smul _ hΦs.aemeasurable, addEquivAddHaarChar_smul_map lamV A]

end Graded

section Product

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, AddCommGroup (X i)]
  [∀ i, TopologicalSpace (X i)] [∀ i, IsTopologicalAddGroup (X i)]
  [∀ i, LocallyCompactSpace (X i)] [∀ i, SecondCountableTopology (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
  {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [LocallyCompactSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]

/-- The Haar modulus of an additive automorphism acting coordinatewise on a finite product
is the product of the coordinate moduli. -/
theorem addEquivAddHaarChar_eq_prod_of_coordinates
    (e : (∀ i, X i) ≃ₜ+ V) (a : V ≃ₜ+ V) (b : ∀ i, X i ≃ₜ+ X i)
    (h : ∀ x, a (e x) = e (fun i => b i (x i))) :
    addEquivAddHaarChar a = ∏ i, addEquivAddHaarChar (b i) := by
  classical
  have : BorelSpace (∀ i, X i) := Pi.borelSpace
  let ν (i : ι) : Measure (X i) := Measure.addHaar
  let π : Measure (∀ i, X i) := Measure.pi ν
  have : π.IsAddHaarMeasure := by
    change (Measure.pi fun i => (Measure.addHaar : Measure (X i))).IsAddHaarMeasure
    infer_instance
  let η : Measure V := π.map e
  have : η.IsAddHaarMeasure := e.isAddHaarMeasure_map π
  have : η.Regular := inferInstance
  let Φ (x : ∀ i, X i) (i : ι) := b i (x i)
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun i =>
    (b i).continuous.measurable.comp (measurable_pi_apply i)
  have : ∀ i, ((ν i).map (b i)).IsAddHaarMeasure := fun i => (b i).isAddHaarMeasure_map (ν i)
  have : ∀ i, SigmaFinite ((ν i).map (b i)) := fun _ => inferInstance
  have hf : π.map Φ = Measure.pi (fun i => (ν i).map (b i)) := by
    change (Measure.pi ν).map (fun x i => b i (x i)) = _
    exact Measure.pi_map_pi (fun i => (show Measurable (b i : X i → X i) from
      (b i).continuous.measurable).aemeasurable)
  have hprod : (∏ i, addEquivAddHaarChar (b i)) • π.map Φ = π := by
    rw [hf, ← pi_nnreal_smul]
    exact congrArg Measure.pi (funext fun i => addEquivAddHaarChar_smul_map (ν i) (b i))
  have hcoord : a ∘ e = e ∘ Φ := funext h
  apply addEquivAddHaarChar_eq_of_smul_map η a
  change (∏ i, addEquivAddHaarChar (b i)) • (π.map e).map a = π.map e
  have he : Measurable (e : (∀ i, X i) → V) := e.continuous.measurable
  have ha : Measurable (a : V → V) := a.continuous.measurable
  rw [Measure.map_map ha he, hcoord, ← Measure.map_map he hΦ,
    ← Measure.map_smul _ he.aemeasurable, hprod]

end Product

section TwoFactors

variable {X₁ X₂ : Type*} [AddCommGroup X₁] [TopologicalSpace X₁] [IsTopologicalAddGroup X₁]
  [LocallyCompactSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
  [AddCommGroup X₂] [TopologicalSpace X₂] [IsTopologicalAddGroup X₂]
  [LocallyCompactSpace X₂] [SecondCountableTopology X₂] [MeasurableSpace X₂] [BorelSpace X₂]
  {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [LocallyCompactSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]

/-- The Haar modulus of an additive automorphism acting factorwise on a product of two
groups is the product of the two moduli. -/
theorem addEquivAddHaarChar_eq_mul_of_prod
    (e : X₁ × X₂ ≃ₜ+ V) (a : V ≃ₜ+ V) (b₁ : X₁ ≃ₜ+ X₁) (b₂ : X₂ ≃ₜ+ X₂)
    (h : ∀ x, a (e x) = e (b₁ x.1, b₂ x.2)) :
    addEquivAddHaarChar a = addEquivAddHaarChar b₁ * addEquivAddHaarChar b₂ := by
  have : BorelSpace (X₁ × X₂) := Prod.borelSpace
  let ν₁ : Measure X₁ := Measure.addHaar
  let ν₂ : Measure X₂ := Measure.addHaar
  let π : Measure (X₁ × X₂) := ν₁.prod ν₂
  have : π.IsAddHaarMeasure := by
    change (ν₁.prod ν₂).IsAddHaarMeasure
    infer_instance
  let η : Measure V := π.map e
  have : η.IsAddHaarMeasure := e.isAddHaarMeasure_map π
  have : η.Regular := inferInstance
  have hb₁ : Measurable b₁ := b₁.continuous.measurable
  have hb₂ : Measurable b₂ := b₂.continuous.measurable
  have : (ν₁.map b₁).IsAddHaarMeasure := b₁.isAddHaarMeasure_map ν₁
  have : (ν₂.map b₂).IsAddHaarMeasure := b₂.isAddHaarMeasure_map ν₂
  have hf : π.map (Prod.map b₁ b₂) = (ν₁.map b₁).prod (ν₂.map b₂) :=
    (Measure.map_prod_map ν₁ ν₂ hb₁ hb₂).symm
  have hprod : (addEquivAddHaarChar b₁ * addEquivAddHaarChar b₂) • π.map (Prod.map b₁ b₂) =
      π := by
    rw [hf, mul_smul, ← Measure.prod_smul_right, ← Measure.prod_smul_left,
      addEquivAddHaarChar_smul_map ν₁ b₁, addEquivAddHaarChar_smul_map ν₂ b₂]
  have hcoord : a ∘ e = e ∘ Prod.map b₁ b₂ := funext h
  apply addEquivAddHaarChar_eq_of_smul_map η a
  change (addEquivAddHaarChar b₁ * addEquivAddHaarChar b₂) • (π.map e).map a = π.map e
  have he : Measurable (e : X₁ × X₂ → V) := e.continuous.measurable
  have ha : Measurable (a : V → V) := a.continuous.measurable
  rw [Measure.map_map ha he, hcoord, ← Measure.map_map he (hb₁.prodMap hb₂),
    ← Measure.map_smul _ he.aemeasurable, hprod]

/-- The Haar modulus is invariant under transport along a topological isomorphism. -/
theorem addEquivAddHaarChar_eq_of_transport (e : X₁ ≃ₜ+ V) (a : V ≃ₜ+ V) (b : X₁ ≃ₜ+ X₁)
    (h : ∀ x, a (e x) = e (b x)) : addEquivAddHaarChar a = addEquivAddHaarChar b := by
  let ν : Measure X₁ := Measure.addHaar
  let η : Measure V := ν.map e
  have : η.IsAddHaarMeasure := e.isAddHaarMeasure_map ν
  have : η.Regular := inferInstance
  have hb : Measurable b := b.continuous.measurable
  have hcoord : a ∘ e = e ∘ b := funext h
  apply addEquivAddHaarChar_eq_of_smul_map η a
  change addEquivAddHaarChar b • (ν.map e).map a = ν.map e
  have he : Measurable (e : X₁ → V) := e.continuous.measurable
  have ha : Measurable (a : V → V) := a.continuous.measurable
  rw [Measure.map_map ha he, hcoord, ← Measure.map_map he hb,
    ← Measure.map_smul _ he.aemeasurable, addEquivAddHaarChar_smul_map ν b]

end TwoFactors

end Langlands.HarmonicAnalysis
