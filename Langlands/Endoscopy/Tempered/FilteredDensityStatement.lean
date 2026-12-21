import Langlands.Endoscopy.Tempered.WeightFiltrationStatement
import Langlands.Endoscopy.Tempered.RadicalDensityStatement

/-! # Relative densities for filtered matrix Lie algebras -/

noncomputable section
open scoped NNReal
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix MeasureTheory MeasureTheory.Measure

/-- The filtration induced on a subspace of matrices. -/
def weightStep {F ι : Type} [Field F] [Fintype ι]
    (W : ℤ → Submodule F (ι → F)) (L : Submodule F (Matrix ι ι F)) (k : ℤ) : Submodule F L :=
  (weightMaps W k).comap L.subtype

/-- A continuous weight whose transformation compensates for the two
absolute determinants under simultaneous conjugation on three subspaces. -/
def HasConjugationDensity {F ι : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Fintype ι] [DecidableEq ι]
    {L : Submodule F (Matrix ι ι F)} (U P V : Submodule F L) (x : V) : Prop :=
    ∃ w : V → ℝ≥0, Continuous w ∧ 0 < w x ∧
      ∀ (g : (Matrix ι ι F)ˣ) (A : U ≃ₗ[F] U) (S : P ≃ₗ[F] P)
        (T : V ≃ₗ[F] V),
      (∀ a, (A a).val.val = g.val * a.val.val * (g⁻¹).val) →
      (∀ p, (S p).val.val = g.val * p.val.val * (g⁻¹).val) →
      (∀ v, (T v).val.val = g.val * v.val.val * (g⁻¹).val) →
      ∀ z, distribHaarChar F (LinearEquiv.det (R := F) (M := P) S) * w z =
        distribHaarChar F (LinearEquiv.det (R := F) (M := V) T) * w (T z)

/-- Homogeneous lifting in positive degrees yields both the infinitesimal
orbit condition and a continuous weight on the step of degree two. -/
def FilteredDensityStatement : Prop :=
  ∀ {F ι : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Fintype ι] [DecidableEq ι]
    (L : Submodule F (Matrix ι ι F)) (h : L),
    (∀ z ∈ L, ∀ y ∈ L, z * y - y * z ∈ L) →
    (∀ z ∈ L, (∀ y ∈ L, (z * y).trace = 0) → z = 0) →
    let W := fun j : ℤ => Module.End.eigenspace h.val.mulVecLin (j : F)
    let R := weightStep W L
    (⨆ i, W i) = ⊤ → ∀ x : R 2,
    (∀ d : ℤ, 0 < d → ∀ z ∈ L, h.val * z - z * h.val = (d : F) • z →
      ∃ y ∈ L, h.val * y - y * h.val = ((d - 2 : ℤ) : F) • y ∧
        x.val.val * y - y * x.val.val = z) →
    (∀ z : R 2, ∃ y : R 0, x.val.val * y.val.val - y.val.val * x.val.val = z.val.val) ∧
    HasConjugationDensity (R (-1)) (R 0) (R 2) x

end Langlands.Endoscopy.Tempered
