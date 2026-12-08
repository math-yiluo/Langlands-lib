import Langlands.Representation.Shahidi.ThreeBlockJacquetCoordinates

/-! # The Jacquet integration in the three-block open cell

The character and the product Haar measure agree under the change of
variables between the two nested integrations. -/

noncomputable section

open MeasureTheory

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis RankinSelberg

universe uF

variable {F : Type uF} [Field F] [TopologicalSpace F] [MeasurableSpace F]
  {a b c : ℕ}

local notation "A[" a "]" => a + 1
local notation "Mat[" F ", " r ", " s "]" => Matrix (Fin r) (Fin s) F

/-- The two kernels and the nested evaluation for the left-associated
three-block cell, with ranks transported to the right-associated sum. -/
def threeBlockJacquetLeftIntegrand (ψ : UnitaryAdditiveCharacter F)
    (φ : GeneralLinear (A[a] + (A[b] + A[c])) F → ℂ) :
    Mat[F, A[c], A[a] + A[b]] × Mat[F, A[b], A[a]] → ℂ :=
  fun (Y, Z) => intertwiningJacquetKernel (a + 1 + b) c ψ Y *
    intertwiningJacquetKernel a b ψ Z *
    φ (GeneralLinear.reindex (finCongr (Nat.add_assoc A[a] A[b] A[c]))
      (blockSum (blockWeyl A[a] A[b] F * intertwiningUnipotent A[a] A[b] F Z,
        (1 : GeneralLinear A[c] F)) *
        (blockWeyl (A[a] + A[b]) A[c] F * intertwiningUnipotent (A[a] + A[b]) A[c] F Y)))

/-- The two kernels and the nested evaluation for the right-associated
three-block cell. -/
def threeBlockJacquetRightIntegrand (ψ : UnitaryAdditiveCharacter F)
    (φ : GeneralLinear (A[a] + (A[b] + A[c])) F → ℂ) :
    Mat[F, A[c], A[b]] × Mat[F, A[b] + A[c], A[a]] → ℂ :=
  fun (X, Z) => intertwiningJacquetKernel b c ψ X *
    intertwiningJacquetKernel a (b + 1 + c) ψ Z *
    φ (blockSum ((1 : GeneralLinear A[a] F), blockWeyl A[b] A[c] F *
        intertwiningUnipotent A[b] A[c] F X) *
      (blockWeyl A[a] (A[b] + A[c]) F * intertwiningUnipotent A[a] (A[b] + A[c]) F Z))

variable [MeasurableAdd₂ F] [MeasurableNeg F] [MeasurableMul₂ F]

/-- The two ways of evaluating the nested cell integrand coincide under the
three-block change of variables. -/
theorem threeBlockJacquetIntegrand_change (ψ : UnitaryAdditiveCharacter F)
    (φ : GeneralLinear (A[a] + (A[b] + A[c])) F → ℂ) :
    threeBlockJacquetLeftIntegrand ψ φ =
      threeBlockJacquetRightIntegrand ψ φ ∘ threeBlockJacquetChange := by
  funext p
  obtain ⟨Y, Z⟩ := p
  simp only [threeBlockJacquetLeftIntegrand, threeBlockJacquetRightIntegrand, Function.comp_apply,
    reindex_threeBlockJacquetPoint, threeBlockJacquetChange_kernels]

variable (ν : AdditiveHaarMeasure F) [SigmaFinite ν.measure]

/-- The nested integrals have the same value when the joint integrand is
integrable. This uses the exact rectangular measures on both sides. -/
theorem threeBlockJacquet_integral_eq (ψ : UnitaryAdditiveCharacter F)
    (φ : GeneralLinear (A[a] + (A[b] + A[c])) F → ℂ)
    (hφ : Integrable (threeBlockJacquetLeftIntegrand ψ φ)
      ((rectangularMeasure ν A[c] (A[a] + A[b])).prod (rectangularMeasure ν A[b] A[a]))) :
    (∫ Y, ∫ Z, threeBlockJacquetLeftIntegrand ψ φ (Y, Z) ∂rectangularMeasure ν A[b] A[a]
      ∂rectangularMeasure ν A[c] (A[a] + A[b])) =
    ∫ X, ∫ Z, threeBlockJacquetRightIntegrand ψ φ (X, Z) ∂rectangularMeasure ν (A[b] + A[c]) A[a]
      ∂rectangularMeasure ν A[c] A[b] := by
  have hpres := measurePreserving_threeBlockJacquetChange
    (a := A[a]) (b := A[b]) (c := A[c]) ν
  have he := threeBlockJacquetIntegrand_change ψ φ
  have hi := (hpres.integrable_comp_emb (threeBlockJacquetChange.measurableEmbedding)).mp
    (he ▸ hφ)
  rw [← integral_prod _ hφ, ← integral_prod _ hi, he]
  exact hpres.integral_comp' _

end Langlands.Shahidi
