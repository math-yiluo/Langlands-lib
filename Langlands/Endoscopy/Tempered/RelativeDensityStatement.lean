import Langlands.Endoscopy.Tempered.WeightFiltrationStatement
import Langlands.Endoscopy.Tempered.RadicalDensityStatement

/-! # Conjugation densities over the ground field -/

noncomputable section
open scoped NNReal
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix MeasureTheory MeasureTheory.Measure

/-- The filtration induced on a subspace of matrices. -/
def relativeStep {F E ι : Type} [Field F] [Field E] [Algebra F E] [Fintype ι]
    (W : ℤ → Submodule E (ι → E)) (L : Submodule F (Matrix ι ι E)) (k : ℤ) : Submodule F L :=
  ((weightMaps W k).restrictScalars F).comap L.subtype

/-- A continuous weight whose transformation compensates for the two
absolute determinants under simultaneous conjugation on three subspaces. -/
def HasRelativeDensity {F E ι : Type} [Field F] [Field E] [Algebra F E] [TopologicalSpace E] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Fintype ι] [DecidableEq ι]
    {L : Submodule F (Matrix ι ι E)} (U P V : Submodule F L) (x : V) : Prop :=
    ∃ w : V → ℝ≥0, Continuous w ∧ 0 < w x ∧
      ∀ (g : (Matrix ι ι E)ˣ) (A : U ≃ₗ[F] U) (S : P ≃ₗ[F] P)
        (T : V ≃ₗ[F] V),
      (∀ a, (A a).val.val = g.val * a.val.val * (g⁻¹).val) →
      (∀ p, (S p).val.val = g.val * p.val.val * (g⁻¹).val) →
      (∀ v, (T v).val.val = g.val * v.val.val * (g⁻¹).val) →
      ∀ z, distribHaarChar F (LinearEquiv.det (R := F) (M := P) S) * w z =
        distribHaarChar F (LinearEquiv.det (R := F) (M := V) T) * w (T z)

/-- Filtration duality and lifting give a continuous density with determinants
computed over the base field. -/
def RelativeDensityStatement : Prop :=
  ∀ {F E ι : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [TopologicalSpace E] [IsTopologicalRing E] [Fintype ι] [DecidableEq ι]
    (W : ℤ → Submodule E (ι → E)) (L : Submodule F (Matrix ι ι E)) (t : E →ₗ[F] F),
    Continuous t → (∀ z ∈ L, ∀ y ∈ L, z * y - y * z ∈ L) →
    (∀ k : ℤ, ∀ z ∈ L, z ∈ weightMaps W k ↔
      ∀ y ∈ L, y ∈ weightMaps W (1 - k) → t (z * y).trace = 0) →
    let R := relativeStep W L
    ∀ x : R 2,
    (∀ k : ℤ, 0 < k → ∀ z ∈ L, z ∈ weightMaps W k →
      ∃ y ∈ L, y ∈ weightMaps W (k - 2) ∧ x.val.val * y - y * x.val.val = z) →
    (∀ z : R 2, ∃ y : R 0, x.val.val * y.val.val - y.val.val * x.val.val = z.val.val) ∧
    HasRelativeDensity (R (-1)) (R 0) (R 2) x

end Langlands.Endoscopy.Tempered
