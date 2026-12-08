import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPairingTransport
import Langlands.HarmonicAnalysis.UnitConjugation.IdentityDerivativeChartVolume

/-! # Self-dual measures and unit Haar measures on finite products of algebras -/

noncomputable section

open MeasureTheory

namespace Langlands.HarmonicAnalysis.UnitConjugation

universe u₁ u₂ u₃ u₄

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] {C : ι → Type*}
  [∀ i, AddCommGroup (C i)] [∀ i, Module F (C i)]

/-- The orthogonal sum `((v_i), (v'_i)) ↦ ∑ i, B i (v_i) (v'_i)` of bilinear forms on a finite
product. -/
def piBilinForm (B : ∀ i, LinearMap.BilinForm F (C i)) : LinearMap.BilinForm F (∀ i, C i) :=
  ∑ i, (B i).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

theorem piBilinForm_apply (B : ∀ i, LinearMap.BilinForm F (C i)) (v v' : ∀ i, C i) :
    piBilinForm B v v' = ∑ i, B i (v i) (v' i) := by
  simp [piBilinForm, LinearMap.sum_apply]

variable {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- The orthogonal sum `((v, w), (v', w')) ↦ B₁ v v' + B₂ w w'` of two bilinear forms on a
product. -/
def prodBilinForm (B₁ : LinearMap.BilinForm F V) (B₂ : LinearMap.BilinForm F W) :
    LinearMap.BilinForm F (V × W) :=
  B₁.compl₁₂ (LinearMap.fst F V W) (LinearMap.fst F V W) +
    B₂.compl₁₂ (LinearMap.snd F V W) (LinearMap.snd F V W)

theorem prodBilinForm_apply (B₁ : LinearMap.BilinForm F V) (B₂ : LinearMap.BilinForm F W)
    (v v' : V × W) : prodBilinForm B₁ B₂ v v' = B₁ v.1 v'.1 + B₂ v.2 v'.2 :=
  rfl

/-- **Self-dual and unit Haar measures on finite products.** Let `F` be a nonarchimedean local
field and consider finite-dimensional `F`-algebras with their module topologies and Borel
σ-algebras, a nontrivial continuous unitary character `ψ` of `F`, and symmetric nondegenerate
bilinear forms on the algebras.

1. For a finite family `C i`: the self-dual measure of the orthogonal sum `piBilinForm B` on
   `∏ C i` is the product of the self-dual measures, and for additive Haar measures `μ i` the
   unit Haar measure `unitHaarOfAdditive` of the product measure corresponds, under
   `(∏ C i)ˣ ≃ ∏ (C i)ˣ`, to the product of the unit Haar measures.
2. For two algebras `C₁` and `C₂`: the same with `prodBilinForm`, the product measure
   `Measure.prod` and `(C₁ × C₂)ˣ ≃ C₁ˣ × C₂ˣ`.

The field, the index type and the algebras may lie in different universes. -/
def SelfDualPiStatement : Prop :=
  ∀ (F : Type u₁) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F],
    (∀ (ι : Type u₂) [Fintype ι] (C : ι → Type u₃) [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
      [∀ i, FiniteDimensional F (C i)] [∀ i, TopologicalSpace (C i)]
      [∀ i, IsModuleTopology F (C i)] [∀ i, MeasurableSpace (C i)] [∀ i, BorelSpace (C i)]
      [∀ i, MeasurableSpace (C i)ˣ] [∀ i, BorelSpace (C i)ˣ]
      [MeasurableSpace (∀ i, C i)ˣ] [BorelSpace (∀ i, C i)ˣ],
      letI : ∀ i, IsTopologicalRing (C i) := fun i => IsModuleTopology.isTopologicalRing F (C i)
      letI : ∀ i, LocallyCompactSpace (C i) := fun i =>
        locallyCompactSpace_of_finiteDimensional F (C i)
      letI : LocallyCompactSpace (∀ i, C i) := Pi.locallyCompactSpace_of_finite
      (∀ (ψ : UnitaryAdditiveCharacter F) (B : ∀ i, LinearMap.BilinForm F (C i)),
        (∀ i, (B i).IsSymm) → (∀ i, (B i).Nondegenerate) →
        ∀ [∀ i, SigmaFinite (pairingSelfDualMeasure ψ (B i))],
          pairingSelfDualMeasure ψ (piBilinForm B) =
            Measure.pi fun i => pairingSelfDualMeasure ψ (B i)) ∧
      ∀ (μ : ∀ i, Measure (C i)) [∀ i, (μ i).IsAddHaarMeasure] [∀ i, SigmaFinite (μ i)]
        [∀ i, SigmaFinite (unitHaarOfAdditive (C i) (μ i))],
        (unitHaarOfAdditive (∀ i, C i) (Measure.pi μ)).map MulEquiv.piUnits =
          Measure.pi fun i => unitHaarOfAdditive (C i) (μ i)) ∧
    ∀ (C₁ : Type u₃) (C₂ : Type u₄) [Ring C₁] [Ring C₂] [Algebra F C₁] [Algebra F C₂]
      [FiniteDimensional F C₁] [FiniteDimensional F C₂] [TopologicalSpace C₁]
      [TopologicalSpace C₂] [IsModuleTopology F C₁] [IsModuleTopology F C₂]
      [MeasurableSpace C₁] [BorelSpace C₁] [MeasurableSpace C₂] [BorelSpace C₂]
      [MeasurableSpace C₁ˣ] [BorelSpace C₁ˣ] [MeasurableSpace C₂ˣ] [BorelSpace C₂ˣ]
      [MeasurableSpace (C₁ × C₂)ˣ] [BorelSpace (C₁ × C₂)ˣ],
      letI := IsModuleTopology.isTopologicalRing F C₁
      letI := IsModuleTopology.isTopologicalRing F C₂
      letI := locallyCompactSpace_of_finiteDimensional F C₁
      letI := locallyCompactSpace_of_finiteDimensional F C₂
      (∀ (ψ : UnitaryAdditiveCharacter F) (B₁ : LinearMap.BilinForm F C₁)
        (B₂ : LinearMap.BilinForm F C₂), B₁.IsSymm → B₂.IsSymm → B₁.Nondegenerate →
        B₂.Nondegenerate →
        ∀ [SigmaFinite (pairingSelfDualMeasure ψ B₁)] [SigmaFinite (pairingSelfDualMeasure ψ B₂)],
          pairingSelfDualMeasure ψ (prodBilinForm B₁ B₂) =
            (pairingSelfDualMeasure ψ B₁).prod (pairingSelfDualMeasure ψ B₂)) ∧
      ∀ (μ₁ : Measure C₁) (μ₂ : Measure C₂) [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure]
        [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite (unitHaarOfAdditive C₂ μ₂)],
        (unitHaarOfAdditive (C₁ × C₂) (μ₁.prod μ₂)).map MulEquiv.prodUnits =
          (unitHaarOfAdditive C₁ μ₁).prod (unitHaarOfAdditive C₂ μ₂)

end Langlands.HarmonicAnalysis.UnitConjugation
