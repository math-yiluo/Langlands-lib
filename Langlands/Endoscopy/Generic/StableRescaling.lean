import Langlands.Endoscopy.Generic.SignedRescaling
import Langlands.Endoscopy.Generic.StableRayRows

/-! # A normalization of stable orbital sums from coherent torus measures -/

namespace Langlands.Endoscopy.Generic

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Tempered Tempered.KernelRows Tempered.ChartRows LieKernel LieTrace Filter TraceFormula
open MeasureTheory HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Topology NNReal

universe i r s u

set_option maxHeartbeats 1800000 in
/-- Simultaneously normalize the centralizers against the regular Lie tori,
then compute the unweighted stable sum times a single group discriminant. -/
def StableRescalingStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (hp : LieTrace.Converges P)
      {I : Type i} (p : I → rationalPoints G)
      (T : TwistedTransferDatum.{0,i,r} (rationalPoints G) (MonoidHom.id _) I),
      CoherentMeasures G P.dg P.measures → T.IsNormalized P.dg.val →
      IsClassSystem (MonoidHom.id _) (fun c y => y ∈ groupClass G (p c)) T.rep →
      ∃ a : rationalPoints G → ℝ≥0, (∀ y, 0 < a y) ∧
        let T₀ := rescaleTwisted T a
        T₀.IsNormalized P.dg.val ∧
        (∀ {Z : Type u} [AddCommGroup Z] [Module ℂ Z] (SO : I → Z →ₗ[ℂ] ℂ)
          (f : rationalPoints G → ℂ) (h : Z), T₀.Matches SO f h ↔ T.Matches SO f h) ∧
        (∀ c j, let y := T₀.rep c j
          ∀ (v : Space G) (hv : Regular G v), torus G v = twistedCentralizer (MonoidHom.id _) y →
            (T₀.centralizerMeasure y).map Subtype.val = (P.measures v hv).dh.map Subtype.val) ∧
        let T' := { T₀ with factor := fun _ _ => 1 }
        ∀ (e : OpenPartialHomeomorph (Space G) (rationalPoints G)) (x : Space G)
          {Q : Type s} (A : OrbitalRows G Q) (hA : ∀ q j, Regular G (A.point q j)) (q : Q)
          (d rank : ℕ) (c : ℕ → I) (t : ℕ → Fˣ),
          0 ∈ e.source → e 0 = 1 → (∀ y ∈ e.source, IsLieExponential G y (e y)) →
          LieOrbitRepresentatives (rationalPoints G) (stable G (SeparableClosure F) x) (A.point q) →
          (∀ j, A.weight q j = 1) → (∀ j, orbitDim G (A.point q j) = d) →
          Module.finrank F (Space G) = d + rank → Tendsto (fun l => (t l : F)) atTop (𝓝 0) →
          (∀ᶠ l in atTop, e (t l ^ 2 • x) ∈ groupClass G (p (c l))) →
          ∀ φ, ∀ᶠ l in atTop,
            (twistedDiscriminantFactor F (conjugation G (p (c l))).toLinearEquiv : ℂ) *
              ordinarySum T' (c l) (chartTransport e (regularDilation d (t l) φ)) =
              ((dilationRadius (t l) ^ 2) ^ rank)⁻¹ * (rows P hp A hA q).value φ

end Langlands.Endoscopy.Generic
