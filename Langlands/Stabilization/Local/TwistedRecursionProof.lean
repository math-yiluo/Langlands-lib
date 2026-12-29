import Langlands.Stabilization.Local.TwistedRecursion
import Langlands.Stabilization.Local.TwistedSingularProof
import Langlands.Stabilization.Local.CompactThetaProof
import Langlands.Stabilization.Local.CompactWeightedProof

/-! # Compact weighted rows of measured point integrals -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local
open Langlands.Stabilization.Local.Weighted HarmonicAnalysis GMFamily CompactSystem
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w

set_option maxHeartbeats 1200000 in
theorem twistedRecursion : TwistedRecursionStatement.{w} := by
  intro F _ _ _ _ _ M N _ _ G L D S H
  have point (p : rationalPoints M.G) (g : N) :
      (∀ f, D.form p g f = D.value p g f) ∧
      ∀ b f, D.form p g ((twistedHeight (G g).α).compactCut b f) =
        b (imageHeight L p g) * D.form p g f := by
    obtain ⟨J, ⟨hj, hc⟩, _⟩ :=
      ((twistedSingular.{w} (L g)).1 (D.A p g) (D.Q p g)).2 (D.converges p g)
    have hex : ∃ J : (G g).tests.Test →ₗ[ℂ] ℂ, ∀ f, J f = D.value p g f := ⟨J, hj⟩
    have he : ∀ f, D.form p g f = D.value p g f := by
      unfold PointFamily.form
      rw [dite_eq_left hex]
      exact hex.choose_spec
    refine ⟨he, fun b f => ?_⟩
    have hv (u : (G g).tests.Test) : D.form p g u = J u := (he u).trans (hj u).symm
    exact (hv _).trans ((hc b f).trans (congrArg (b (imageHeight L p g) * ·) (hv f).symm))
  have he (p : rationalPoints M.G) (g : N) := (point p g).1
  have hc (p : rationalPoints M.G) : S.Conjugation (D.form p) H.δ H.q := by
    intro g y f
    refine ⟨?_, (H.conjugation g y f).2⟩
    simp only [he]
    exact (H.conjugation g y f).1 p
  have hr (p : rationalPoints M.G) :=
    (compactThetaStatement S (D.form p)).2.2 H.δ H.q H.density (hc p)
  refine ⟨he, ?_, ?_, ?_⟩
  · intro p
    have hrow : S.Recursion (D.form p) (D.row S p) := (hr p).1
    refine ⟨hrow, fun R h => recursion_unique S (D.form p) R _ h hrow,
      (hr p).2, ?_⟩
    intro g
    induction g using WellFoundedLT.induction with
    | _ g ih =>
      intro b f
      erw [hrow g ((twistedHeight (G g).α).compactCut b f), hrow g f, (point p g).2 b f,
        mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      have lt := (Finset.mem_filter.mp hl).2
      obtain ⟨u, hu⟩ := classOf_surjective (G l).tests (S.cφ l g f)
      erw [H.cut l g lt f b u hu, ih l lt (b ∘ H.project l g) u, Function.comp_apply,
        H.heights l g lt, hu]
  · refine CompactSystem.support S (Conjugators (rationalTwist M.α))
      (fun p : rationalPoints M.G => {p}) D.form (D.row S) (fun p => (hr p).1) ?_
    intro g f
    obtain ⟨Ω, hΩ, h⟩ := (twistedSingular.{w} (L g)).2 f
    exact ⟨Ω, hΩ, fun p hp => (he p g f).trans
      (h p (Set.disjoint_singleton_left.mp hp) (D.A p g) (D.Q p g))⟩
  · intro φ hoff hφ p I hi
    exact CompactSystem.link S (D.form p) (D.row S p) (hr p).1 φ hoff
      (fun l => S.compactTheta (φ l))
      (fun l => ((compactThetaStatement S (φ l)).2.2 H.δ H.q H.density (hφ l)).1)
      I (fun g f => (he p g f).trans (hi g f))

end Langlands.Stabilization.Local.Twisted
