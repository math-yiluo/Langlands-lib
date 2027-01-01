import Langlands.Endoscopy.Generic.RowContraction
import Langlands.Endoscopy.Tempered.StableExponentialStatement
import Langlands.Endoscopy.LieKernel.Analysis

/-! # The common contraction of raw stable orbital sums -/

namespace Langlands.Endoscopy.Generic

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Tempered Tempered.ChartRows LieKernel TraceFormula MeasureTheory HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe i r a

set_option maxHeartbeats 1200000 in
/-- A common scalar for finite linear combinations of stable rows, using
coherent measures on the centralizers of the representatives. -/
def StableRowContractionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (dg : Ambient G) (m : Measures G dg)
    (e : OpenPartialHomeomorph (Space G) (rationalPoints G)) (U : Set (Space G))
    (d rank : ℕ) (t : Fˣ) {I : Type i} (p : I → rationalPoints G)
    (T : TwistedTransferDatum.{0,i,r} (rationalPoints G) (MonoidHom.id _) I),
    CoherentMeasures G dg m → (∀ x ∈ e.source, IsLieExponential G x (e x)) →
    U ⊆ e.source → (∀ x ∈ U, t ^ 2 • x ∈ e.source) → Module.finrank F (Space G) = d + rank →
    IsClassSystem (MonoidHom.id _) (fun c y => y ∈ groupClass G (p c)) T.rep →
    T.IsNormalized dg.val → T.factor = (fun _ _ => 1) →
    (∀ c s, let y := T.rep c s
      ∀ v (hv : Regular G v), torus G v = twistedCentralizer (MonoidHom.id _) y →
        (T.centralizerMeasure y).map Subtype.val = (m v hv).dh.map Subtype.val) →
    ∀ {J : Type a} [Fintype J] (j k : J → I) (w : J → ℂ),
      (∀ a x, x ∈ U → e x ∈ groupClass G (p (j a)) → Regular G x) →
      (∀ a, (∀ x ∈ U, e x ∉ groupClass G (p (j a)) ∧
                         e (t ^ 2 • x) ∉ groupClass G (p (k a))) ∨
        ∃ v ∈ U, e v ∈ groupClass G (p (j a)) ∧ e (t ^ 2 • v) ∈ groupClass G (p (k a))) →
      ∀ φ b b', InChart e φ b → Function.support b ⊆ e '' U →
        InChart e (regularDilation d t φ) b' →
        (∑ a, w a * ordinarySum T (k a) b') =
          (dilationRadius t ^ (d + 2 * rank))⁻¹ * ∑ a, w a * ordinarySum T (j a) b

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.StableRowContractionStatement
