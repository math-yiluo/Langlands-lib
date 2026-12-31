import Langlands.Stabilization.Ordinary.Local.KOrbitalChambers
import Mathlib.Order.Filter.Pi
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! # Finite regular comparisons for products of measured real Levi distributions -/

noncomputable section
open Filter Topology Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer KOrbital
open Langlands.Stabilization.Local.WeightedReal
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

variable {K : MW.KSpace} {L : MW.KLeviSpace K} {B : ∀ i, L.Cover i}
  (R : L.InducedSpace B) (C : KOrbital.Data R.toKSpace)

/-- Chamber hypotheses at every equisingular rational class. -/
def kEquiCharts : Prop :=
  ∀ s : kEquiIndex L,
    ∃ T : ArchOrbital.Chamber.Presentation (invariant C) (locus (kEquiOrbit R s)),
      kLeviPatches R C s T

/-- A path of measured regular evaluations on a right germ. -/
def kMeasuredRay (p : ℝ → kEquiGeom R C ⊗[ℂ] DualMes C) : Prop :=
  ∃ (s : kEquiIndex L) (q : (invariant C).Ray), kLeviRay R C s q ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), q.point t ∈ kCommonRegular R ∧
      ∃ δ : kEquiGeom R C, δ.val.toLinearMap = (invariant C).tests.eval (q.point t) ∧
        p t = δ ⊗ₜ[ℂ] (coord C).toLinearMap

/-- The paths depend on the measured input and work for every pair
of locally represented functionals. -/
def kFiniteComparison (x : kEquiGeom R C ⊗[ℂ] DualMes C)
    (P : Finset (ℝ → kEquiGeom R C ⊗[ℂ] DualMes C)) : Prop :=
  (∀ p ∈ P, kMeasuredRay R C p) ∧
    ∀ F G, kEquiLocal R C F → kEquiLocal R C G →
      (∀ p ∈ P, ∀ᶠ t in 𝓝[>] (0 : ℝ), F (p t) = G (p t)) → F x = G x

/-- At finitely many real places a fixed tuple of measured inputs
requires only finitely many comparisons on products of common regular rays. -/
def KOrbitalProductStatement : Prop :=
  ∀ (V : Type) [Finite V] [DecidableEq V] (K : V → MW.KSpace)
    (L : ∀ v, MW.KLeviSpace (K v)) (B : ∀ v i, (L v).Cover i)
    (R : ∀ v, (L v).InducedSpace (B v)) (C : ∀ v, KOrbital.Data (R v).toKSpace),
    (∀ v, ∀ i : (L v).support, FiniteGeometricOuterOrder ((K v).θ i.val)) →
    (∀ v, kEquiCharts (R v) (C v)) →
    let E := fun v => ↥(kEquiGeom (R v) (C v)) ⊗[ℂ] DualMes (C v)
    ∀ x : ∀ v, E v, ∃ P : ∀ v, Finset (ℝ → E v),
      (∀ v, kFiniteComparison (R v) (C v) (x v) (P v)) ∧
      ∀ F G : MultilinearMap ℂ E ℂ,
        (∀ y v, kEquiLocal (R v) (C v) (F.toLinearMap y v)) →
        (∀ y v, kEquiLocal (R v) (C v) (G.toLinearMap y v)) →
        (∀ p : ∀ v, ↥(P v), ∀ᶠ t in Filter.pi (fun _ : V => 𝓝[>] (0 : ℝ)),
          F (fun v => (p v).val (t v)) = G (fun v => (p v).val (t v))) →
        F x = G x

end Langlands.Stabilization.Ordinary.Local
