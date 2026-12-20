import Langlands.Endoscopy.Weighted.DiagramLieCoverClass
import Langlands.Endoscopy.Weighted.DiagramLieCoverLift

/-! # Splitting rational toral Lie classes along the simply connected derived cover -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Nonstandard CentralProjection
open scoped _root_.CategoryTheory.MonObj TensorProduct

/-- Rational toral Lie classes split into a simply connected and a central component. -/
theorem diagramLieCover : DiagramLieCoverStatement := by
  intro F K _ _ _ _ _ G _ _ d
  refine ⟨fun y => DiagramLieCoverTorus.central_iff d y, ?_⟩
  intro A _ _ a f e j hc hA
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have hroots := hc.roots
  have hcoroots := hc.coroots
  have hdec : ∀ g : Lie.AffinePoints G K, ∃ a' : Lie.AffinePoints A K,
      ∃ c : Lie.AffinePoints G K, c ∈ (center G).carrier
        ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of (CommRingCat.of F) K))) ∧
        g = c * (a' ≫ f.hom.hom) := by
    obtain ⟨D, i, p, h, rfl⟩ := hc.cover
    exact fun g => h.exists_central_mul_lift g
  refine ⟨?_, ?_, fun x y => ⟨?_, fun x' y' => ?_, ?_, fun Z hZ => ?_⟩⟩
  · obtain ⟨D, i, p, h, rfl⟩ := hc.cover
    exact DiagramLieCoverLie.targetMapLinear_injective h
  · have hfun : Function.uncurry (diagramLiePoint a d e) =
        diagramToralPoint (pinningDatum d) K ∘ DiagramLieCoverLattice.psi e (K := K) :=
      funext fun v => DiagramLieCoverLattice.lie_eq e v.1 v.2
    rw [hfun]
    exact DiagramLieCoverLattice.toral_bijective.comp
      (DiagramLieCoverLattice.psi_bijective e j hroots hcoroots hA.1)
  · exact DiagramLieCoverLattice.regular_lie e j hroots x y
  · exact DiagramLieCoverLattice.orbit_lie e j hroots hcoroots hA.1 x x' y y'
  · constructor
    · intro h
      exact ⟨fun σ => ((DiagramLieCoverLattice.fixedBy_lie e j hroots hcoroots hA.1
          (hc.star σ) _ x y).mp (h σ)).1,
        fun σ => ((DiagramLieCoverLattice.fixedBy_lie e j hroots hcoroots hA.1
          (hc.star σ) _ x y).mp (h σ)).2⟩
    · rintro ⟨h1, h2⟩ σ
      exact (DiagramLieCoverLattice.fixedBy_lie e j hroots hcoroots hA.1
        (hc.star σ) _ x y).mpr ⟨h1 σ, h2 σ⟩
  · exact DiagramLieCoverClass.class_eq hc hdec x y hZ

end Langlands.Endoscopy.Weighted
