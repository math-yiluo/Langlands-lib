import Langlands.Endoscopy.Tempered.StableDiscriminantStatement
import Langlands.Endoscopy.Tempered.OrdinaryDilationStatement

/-! # Matching rational representatives along a stable exponential ray -/

namespace Langlands.Endoscopy.Generic

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Tempered Tempered.KernelRows Tempered.ChartRows LieKernel Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Topology

universe i r

/-- Match rational representatives of a fixed stable Lie orbit with those
of its shrinking exponentials, retaining the discriminant factor on each
class. -/
def OrdinaryRayClassesStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (e : OpenPartialHomeomorph (Space G) (rationalPoints G)) (x : Space G)
      {n : ℕ} (z : Fin n → Space G) {I : Type i}
      (T : TwistedTransferDatum.{0,i,r} (rationalPoints G) (MonoidHom.id _) I)
      (N : I → rationalPoints G → Prop) (c : ℕ → I) (t : ℕ → Fˣ),
    0 ∈ e.source → (∀ y ∈ e.source, IsLieExponential G y (e y)) →
    LieOrbitRepresentatives (rationalPoints G) (stable G (SeparableClosure F) x) z →
    IsClassSystem (MonoidHom.id _) N T.rep → Tendsto (fun l => (t l : F)) atTop (𝓝 0) →
    (∀ᶠ l in atTop, ∀ y, N (c l) y ↔ y ∈ groupClass G (e (t l ^ 2 • x))) →
    ConjugacyChart e ∧ ∀ᶠ l in atTop, ∃ idx : Fin n ≃ T.Rep (c l), ∀ j,
      let y := T.rep (c l) (idx j)
      (∃ p : rationalPoints G, p⁻¹ * y * p = e (t l ^ 2 • z j)) ∧
      (twistedDiscriminantFactor F (conjugation G y).toLinearEquiv : ℂ) =
        dilationRadius (t l) ^ orbitDim G (z j) * (lieDiscriminantFactor F (z j) : ℂ)

end Langlands.Endoscopy.Generic
