import Langlands.Endoscopy.Weighted.OrbitDeformation

/-! # Recovering integrability of intermediate weights from the modified heights -/

noncomputable section
open Classical Filter Topology MeasureTheory Module
open Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight

universe t m e

attribute [local instance] radicalTop radicalMeasurable

namespace OrbitChart

variable {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)} {D : ℕ}
  {R : RadicalOrbit F S} (C : OrbitChart.{t,m} R D)

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : MeasurableSpace F := borel F

/-- The index allows factors equal to one, so the same tuple length also
covers terms of smaller degree. -/
def padded {k : ℕ} (p : Fin k → Option C.L.Ω) : C.Weight :=
  fun b x n => (∏ j, (p j).elim 1 (fun ω => Real.log (C.values b x n ω)) : ℝ)

/-- A pointwise expansion on the test support at a fixed central parameter. -/
def ExpansionAt (k : ℕ) (w : C.Weight) (b : Torus F I) : Prop :=
  ∃ c : (Fin k → Option C.L.Ω) → ℂ, ∀ᵐ y ∂C.dy, ∀ᵐ x ∂C.dx, ∀ᵐ n ∂C.du,
    C.pull b y x n ≠ 0 → w b x n = ∑ p, c p * C.padded p b x n

end OrbitChart

/-- The scalar coefficients can depend on the central point. No bound on
the coefficients as the point approaches one is required. -/
def ExpansionIntegralStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)) (R : RadicalOrbit F S) (D : ℕ) (C : OrbitChart.{t,m} R D) (k : ℕ),
    ∀ᶠ b in 𝓝[positions F S] 1, ∀ w : C.Weight, C.ExpansionAt k w b → C.IntegrableAt w b

/-- Project the unmodified heights to each intermediate center. Only a
constant in the integration variables is added in each chamber. -/
def IntermediateExpansionStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)) (R : RadicalOrbit F S) (D : ℕ) (C : OrbitChart.{t,m} R D)
    (E : Type e) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Φ : Finset E) (a : Submodule ℝ E), IsRootSet Φ → IsLeviSpace Φ a →
    ∀ (A : C.LeviData Φ a), A.HasCoordinates → ∀ᶠ b in 𝓝[positions F S] 1,
      ∀ L, C.ExpansionAt (finrank ℝ (relativeSpace Φ L.val)) (A.weight L) b

/-- In characteristic zero the coordinate condition suffices for the whole
single-chart reduction, including integrability of the individual terms. -/
def ChartReductionStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)) (R : RadicalOrbit F S) (D : ℕ) (C : OrbitChart.{t,m} R D)
    (E : Type e) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Φ : Finset E) (a : Submodule ℝ E), IsRootSet Φ → IsLeviSpace Φ a →
    ∀ (A : C.LeviData Φ a), A.HasCoordinates →
      (∀ᶠ b in 𝓝[positions F S] 1, ∀ L, C.IntegrableAt (A.weight L) b) ∧
      ∃ g ∈ Submodule.span ℂ (radicalTerms.{t,m} F I S D), GenericEq S A.deformation g

def OrbitIntegrabilityStatement : Prop :=
  ExpansionIntegralStatement.{t,m} ∧ IntermediateExpansionStatement.{t,m,e} ∧
  ChartReductionStatement.{t,m,e}

end Langlands.Endoscopy.Weighted.Unramified
