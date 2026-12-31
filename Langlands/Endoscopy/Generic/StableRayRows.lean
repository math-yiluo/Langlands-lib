import Langlands.Endoscopy.Tempered.StableDiscriminantStatement
import Langlands.Endoscopy.Tempered.OrdinaryDilationStatement
import Langlands.Endoscopy.Generic.TwistedIsolation

/-! # Stable orbital evaluation with a coherent family of torus measures -/

namespace Langlands.Endoscopy.Generic

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Tempered Tempered.KernelRows Tempered.ChartRows LieKernel LieTrace Filter TraceFormula
open MeasureTheory HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Topology

universe i r s

/-- Evaluation against the stable row in an ordinary Lie kernel. The group
centralizer Haar measures must come from the same coherent family of torus
measures as the Lie terms. -/
def StableRayRowsStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (hp : LieTrace.Converges P)
      (e : OpenPartialHomeomorph (Space G) (rationalPoints G)) (x : Space G)
      {Q : Type s} (A : OrbitalRows G Q) (hA : ∀ q j, Regular G (A.point q j)) (q : Q)
      (d rank : ℕ) {I : Type i}
      (T : TwistedTransferDatum.{0,i,r} (rationalPoints G) (MonoidHom.id _) I)
      (N : I → rationalPoints G → Prop) (c : ℕ → I) (t : ℕ → Fˣ),
    CoherentMeasures G P.dg P.measures → T.IsNormalized P.dg.val →
    0 ∈ e.source → e 0 = 1 → (∀ y ∈ e.source, IsLieExponential G y (e y)) →
    LieOrbitRepresentatives (rationalPoints G) (stable G (SeparableClosure F) x) (A.point q) →
    (∀ j, A.weight q j = 1) → (∀ j, orbitDim G (A.point q j) = d) →
    Module.finrank F (Space G) = d + rank →
    IsClassSystem (MonoidHom.id _) N T.rep → Tendsto (fun l => (t l : F)) atTop (𝓝 0) →
    (∀ᶠ l in atTop, ∀ y, N (c l) y ↔ y ∈ groupClass G (e (t l ^ 2 • x))) →
    (∀ᶠ l in atTop, ∀ k, let y := T.rep (c l) k
      T.factor (c l) y = twistedDiscriminantFactor F (conjugation G y).toLinearEquiv ∧
      ∃ (v : Space G) (hv : Regular G v), torus G v = twistedCentralizer (MonoidHom.id _) y ∧
        (T.centralizerMeasure y).map Subtype.val = (P.measures v hv).dh.map Subtype.val) →
    ∀ φ, ∀ᶠ l in atTop,
      ordinarySum T (c l) (chartTransport e (regularDilation d (t l) φ)) =
        ((dilationRadius (t l) ^ 2) ^ rank)⁻¹ * (rows P hp A hA q).value φ

end Langlands.Endoscopy.Generic
