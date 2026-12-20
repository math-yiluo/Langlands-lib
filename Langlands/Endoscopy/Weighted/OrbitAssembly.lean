import Langlands.Endoscopy.Weighted.ExtremalHeights

/-! # Finite sums of orbital integrals with modified weights -/

noncomputable section
open Classical Filter Topology MeasureTheory
open Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight

universe t m e

attribute [local instance] radicalTop radicalMeasurable

variable {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)} {D : ℕ}

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : MeasurableSpace F := borel F

/-- On the support of the test, a single modified weight comes from heights
projecting to the specified intermediate data. -/
def OrbitChart.LeviData.Corrects {R : RadicalOrbit F S} {C : OrbitChart.{t,m} R D}
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Φ : Finset E} {a : Submodule ℝ E} (A : C.LeviData Φ a) (v : C.Weight) : Prop :=
  ∀ᶠ b in 𝓝[positions F S] 1, ∀ᵐ y ∂C.dy, ∀ᵐ x ∂C.dx, ∀ᵐ n ∂C.du,
    C.pull b y x n ≠ 0 → ∃ H : Finset E → a, IsPositiveOrthogonalSet Φ a (-H) ∧
      (∀ L, IsPositiveOrthogonalSet Φ L.val (-(A.G L b x n)) ∧
        HeightsUnder Φ Φ L.val a (A.G L b x n) H) ∧
      v b x n = twistedWeight Φ a (modified a H A.α (parameters A.χ A.c b))

/-- Integrate the signed Levi formula in the given order of integration. -/
def CorrectedComparisonStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)) (R : RadicalOrbit F S) (D : ℕ) (C : OrbitChart.{t,m} R D)
    (E : Type e) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Φ : Finset E) (a : Submodule ℝ E), IsRootSet Φ → IsLeviSpace Φ a →
    ∀ (A : C.LeviData Φ a) (v : C.Weight), A.Corrects v →
    (∀ᶠ b in 𝓝[positions F S] 1, ∀ L, C.IntegrableAt (A.weight L) b) →
      (∀ᶠ b in 𝓝[positions F S] 1, C.IntegrableAt v b) ∧ GenericEq S (C.orbital v) A.deformation

/-- The degree and all chart data may vary from term to term. -/
def correctedTerms (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (I : Type) [Fintype I] (S : Finset (I → ℤ)) :
    Set (Torus F I → ℂ) :=
  {g | ∃ (R : RadicalOrbit F S) (D : ℕ) (C : OrbitChart.{t,m} R D)
      (E : Type e) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (Φ : Finset E) (a : Submodule ℝ E) (A : C.LeviData Φ a)
      (V : OrbitChart.ExtremalData A) (w : V.Λ → Torus F I → (C.L.ι → F) → V.κ → F)
      (v : C.Weight), C.L.K.Nonempty ∧ IsRootSet Φ ∧ IsLeviSpace Φ a ∧ V.Realizes w ∧
      V.Denominators w ∧ V.Bounds w ∧ A.Corrects v ∧ g = C.orbital v}

/-- A finite linear combination of corrected integrals realizes its actual
limit by a compact polynomial integral expression at the central parameter. -/
def AssemblyLimitStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)), SeparatesConstants F S → ∀ f : Torus F I → ℂ,
    (∃ g ∈ Submodule.span ℂ (correctedTerms.{t,m,e} F I S), GenericEq S f g) →
    let z := limUnder (𝓝[positions F S] 1) f
    CompactValue.{t,m} S f z ∧ Tendsto f (𝓝[positions F S] 1) (𝓝 z)

def OrbitAssemblyStatement : Prop :=
  CorrectedComparisonStatement.{t,m,e} ∧ AssemblyLimitStatement.{t,m,e}

end Langlands.Endoscopy.Weighted.Unramified
