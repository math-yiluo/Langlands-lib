import Langlands.Endoscopy.SL2BruhatJacquet
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Topology.Algebra.Valued.ValuativeRel

/-! # The two summands of the SL₂ principal series at a quadratic character -/

noncomputable section

open Langlands.HarmonicAnalysis
open scoped ValuativeRel

namespace Langlands.Endoscopy.SL2

universe u v

/-- The Jacquet module `V_N` is a line on which `diag(a, a⁻¹)` acts by `e a`. -/
def JacquetLine {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (G F) V) (e : Fˣ → ℂ) : Prop :=
  FiniteDimensional ℂ (Jacquet.Coinvariants ρ (unipotent F)) ∧
    Module.finrank ℂ (Jacquet.Coinvariants ρ (unipotent F)) = 1 ∧
    ∀ (a : Fˣ) x, borelAction ρ (upper a 0) x = e a • x

/-- Over a nonarchimedean local field of characteristic zero and odd residue
characteristic, let `χ` be a nontrivial quadratic character of `Fˣ`. The
normalized principal series `I(χ)` of `SL₂(F)` is the direct sum of two
irreducible, mutually non-isomorphic subrepresentations. The Jacquet module
of each is a line on which `diag(a, a⁻¹)` acts by `χ(a)|a|`. -/
def QuadraticSplitStatement (F : Type u) [Field F] [CharZero F] [TopologicalSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F] : Prop :=
  ringChar 𝓀[F] ≠ 2 →
  ∀ χ : Quasicharacter F, χ ≠ 1 → χ ^ 2 = 1 →
    ∃ V W : Subrepresentation (principalSeries χ 0), IsCompl V W ∧
      V.toRepresentation.IsIrreducible ∧ W.toRepresentation.IsIrreducible ∧
      (∀ f : V.toRepresentation.IntertwiningMap W.toRepresentation, f = 0) ∧
      JacquetLine V.toRepresentation (fun a => (χ a : ℂ) * TateRecovery.absPower a 1) ∧
      JacquetLine W.toRepresentation (fun a => (χ a : ℂ) * TateRecovery.absPower a 1)

end Langlands.Endoscopy.SL2
