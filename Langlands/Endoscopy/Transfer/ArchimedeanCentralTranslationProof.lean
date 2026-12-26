import Langlands.Endoscopy.Transfer.ArchimedeanCentralTranslation

/-! # Proof of simultaneous central translation at an archimedean place -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold
namespace Langlands.Endoscopy.Transfer.Archimedean
open Langlands.Analysis Langlands.GroupScheme SimultaneousTransfer QuotientIntegration
open GeometricTransfer GeometricTransfer.ArchIntegrals
open scoped SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v

private theorem together {P Q : Prop} (p : P) (q : P → Q) : P ∧ Q := ⟨p, q p⟩

theorem centralTranslation : CentralTranslationStatement.{u,v} := by
  intro F _ G H J _ _ _ _ _ _ _ _ _ V W _ _ _ _ _ _ _ _ α θ φ N D E S b f
  refine together ?_ ?_
  · intro g hg z w a hz hw h
    let g' : (aux S W).tests := ⟨g.val, (SetLike.ext_iff.mp (aux_eq S W) _).mpr g.property⟩
    refine together ?_ ?_
    · intro δ R T
      calc
        _ = stableOrbitalIntegral S (CentralTranslation.regular φ w δ.val)
              (Central.translateReps w T) (toAux S W g') :=
          (Central.raw_stable_pull S W hw δ.val T g').symm
        _ = transferSum N D b (h.row δ).val (h.translateReps δ R) f :=
          (hg.2 (h.row δ)).2.2 (h.translateReps δ R) (Central.translateReps w T)
        _ = _ := h.transferSum_pull D V hz δ R f
    · intro he
      refine ⟨hg.1, fun δ => ⟨(hg.2 δ).1, (hg.2 δ).2.1, fun R T => ?_⟩⟩
      have scale (c : ℂ) (k : auxiliaryTests S W) :
          stableOrbitalIntegral S δ.val T (c • k) = c * stableOrbitalIntegral S δ.val T k := by
        rw [stableOrbitalIntegral, stableOrbitalIntegral, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        unfold twistedOrbitalIntegral orbital
        have e := map_smul (restriction (rationalTwist φ) p.val 1 (auxiliaryTests S W)) c k
        change weightedOrbit (rationalTwist φ) p.val le_rfl 1 (c • k).val =
          c • weightedOrbit (rationalTwist φ) p.val le_rfl 1 k.val at e
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with q
        exact congrFun e q
      rw [scale, he δ R T, ← mul_assoc, Units.inv_mul, one_mul]
  · intro forward I z w a h1 hz hw h
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g, fun i => (forward g hg _ _ _ (hz i) (hw i) (h i)).2⟩
    · rintro ⟨g, hg⟩
      obtain ⟨i, hi, hj, hk⟩ := h1
      have hf : Central.pull V (1 : centralPoints G) f = f := by
        apply Subtype.ext
        funext x
        exact congrArg f.val (one_mul x)
      have hgg : translatedAux S W 1 g = g := by
        apply Subtype.ext
        funext x
        exact congrArg g.val (one_mul x)
      exact ⟨g, by simpa only [hi, hj, hk, inv_one, Units.val_one, one_smul, hf, hgg] using hg i⟩

end Langlands.Endoscopy.Transfer.Archimedean
