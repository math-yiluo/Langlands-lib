import Langlands.Stabilization.Ordinary.Local.OrbitalTraceParameter
import Langlands.Stabilization.Local.Weighted.Germs

/-! # Restriction of central-character tests to full trace fibers -/

noncomputable section

open Langlands.Global Langlands.Endoscopy.Global Langlands.GroupScheme
open Langlands.Stabilization.Geometric Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

/-- Take the normalized orbital class and then its germ at `C`. -/
def orbitalTestGerm {F : Type} [Field F] [NumberField F] {v : Place F}
    {H : LocalTestData v} (m : H.Measures) (hc : m.Converges)
    {Y : Type s} [TopologicalSpace Y] (p : H.Index → Y) (C : Set Y) :
    H.Test →ₗ[ℂ] LocalTests (m.tests hc) (regularNear (m.tests hc) p C) :=
  (vanishing (m.tests hc) (regularNear (m.tests hc) p C)).mkQ.comp (m.tests hc).classOf

/-- At a finite place and for a compact parameter set, the orbital germ quotient
can be computed by restricting tests and the global orbital kernel to the full
fibers. Agreement up to conjugation on the fibers also gives equal germs. -/
def TraceFiberRestrictionStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : FinitePlace F)
    (H : LocalTestData (Sum.inr v : Place F)) (m : H.Measures) (hc : m.Converges)
    (J : Type s) (n : H.I → J → ℕ)
    (ρ : ∀ i k, MatrixRepresentation (H.C i).G (Fin (n i k))),
    (∀ i z k, (ρ i k).rationalMatrix (H.embed i z) = 1) →
    let π := fun i => orbitalTraces (H.C i) (n i) (ρ i)
    let p : H.Index → J → AtPlace F (Sum.inr v) := fun a => π a.1 a.2.val
    ∀ C, IsCompact C →
      let T := orbitalTestGerm m hc p C
      Function.Surjective T ∧
      (∀ f : H.Test, T f = 0 ↔ ∃ b ∈ (m.tests hc).kernel,
        ∀ i x, π i x ∈ C → (b i).val x = (f i).val x) ∧
      ∀ (f b : H.Test) (y : ∀ i, (H.C i).points),
        (∀ i x, π i x ∈ C → (b i).val x = (f i).val ((y i)⁻¹ * x * y i)) → T b = T f

end Langlands.Stabilization.Ordinary.Local
