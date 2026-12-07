import Langlands.Shimura.PEL.HarrisKottwitzGeometricSide
import Mathlib.NumberTheory.NumberField.DedekindZeta

/-! # Tamagawa products and rational covolumes for similitude groups -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Filter NumberField
open Langlands.Global Langlands.QuotientIntegration
open scoped ENNReal NNReal Topology

namespace Langlands.Shimura.KottwitzGlobal

/-- The factor at a rational place in the Dedekind zeta function of `L`, evaluated at `1`. -/
def dedekindEulerFactorAt (L : Type) [Field L] [NumberField L]
    (v : Global.FinitePlace ℚ) : ℝ :=
  ∏ᶠ w : {w : Global.FinitePlace L // w.asIdeal.LiesOver v.asIdeal},
    (1 - (Ideal.absNorm w.1.asIdeal : ℝ)⁻¹)⁻¹

variable (L₀ L : Type) [Field L₀] [NumberField L₀] [Field L] [NumberField L]

/-- The local convergence factor for a rational-multiplier unitary similitude group with
centre of its defining algebra `L` and involution fixed field `L₀`. Its character Artin
`L`-function is `ζ_ℚ ζ_L / ζ_{L₀}`. -/
def similitudeConvergenceFactor (v : Global.FinitePlace ℚ) : ℝ≥0 :=
  Real.toNNReal (dedekindEulerFactorAt ℚ v * dedekindEulerFactorAt L v /
    dedekindEulerFactorAt L₀ v)

/-- The leading coefficient at `1` of `ζ_ℚ ζ_L / ζ_{L₀}`. -/
def similitudeConvergenceResidue : ℝ≥0 :=
  Real.toNNReal (dedekindZeta_residue L / dedekindZeta_residue L₀)

section FiniteProduct

variable {H : Type*} [TopologicalSpace H] [MeasurableSpace H]
  {J : Global.FinitePlace ℚ → Type*} [∀ v, TopologicalSpace (J v)]
    [∀ v, MeasurableSpace (J v)]

/-- A finite adelic Haar measure is the convergence-normalized product of the supplied local
Haar measures when it has the corresponding volumes on compact open cylinders. The local
measures are those before insertion of the Artin convergence factors. -/
def IsTamagawaFiniteProduct (component : ∀ v, H → J v) (K : ∀ v, Set (J v))
    (localHaar : ∀ v, Measure (J v)) (factor : Global.FinitePlace ℚ → ℝ≥0) (residue : ℝ≥0)
    (μ : Measure H) : Prop :=
  let base : Set H := {x | ∀ v, component v x ∈ K v}
  (∀ v, IsCompact (K v) ∧ IsOpen (K v)) ∧ 0 < residue ∧
    IsCompact base ∧ IsOpen base ∧ μ base ≠ 0 ∧
    ∀ (U : ∀ v, Set (J v)), (∀ v, IsCompact (U v) ∧ IsOpen (U v)) →
      (∀ᶠ v in cofinite, U v = K v) →
      let B : Set H := {x | ∀ v, component v x ∈ U v}
      IsCompact B → IsOpen B →
      ∃ volume : ℝ≥0, HasProd (fun v => factor v * (localHaar v (U v)).toNNReal) volume ∧
        μ B = ((volume / residue : ℝ≥0) : ℝ≥0∞)

end FiniteProduct

section Covolume

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] (Λ : Subgroup H)
  [MeasurableSpace Λ] [BorelSpace Λ] [MeasurableMul Λ]
  [MeasurableSpace (LeftQuotient Λ)] [BorelSpace (LeftQuotient Λ)]

/-- The rational quotient of a supplied Tamagawa Haar measure on the adelic group with
its real split component removed, with counting measure on the rational subgroup. -/
structure TamagawaCovolume (μT : Measure H) where
  quotient : Measure (LeftQuotient Λ)
  compatible : IsCompatible Λ μT Measure.count quotient
  finite : quotient Set.univ < ∞

/-- The Tamagawa number from the compatible rational quotient of the Tamagawa measure. -/
def tamagawaNumber {μT : Measure H} (T : TamagawaCovolume Λ μT) : ℝ :=
  (T.quotient Set.univ).toReal

end Covolume

end Langlands.Shimura.KottwitzGlobal
