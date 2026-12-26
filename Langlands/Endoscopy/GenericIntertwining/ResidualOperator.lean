import Langlands.Endoscopy.GenericIntertwining.LeviIntegral
import Langlands.Endoscopy.GenericIntertwining.Translation

/-! # Recovering the residual integral from the original same-Levi entry -/

noncomputable section
open MeasureTheory
namespace Langlands.Endoscopy.GenericIntertwining

open HarmonicAnalysis.SmoothWeakIntegral

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D E F : Parabolic G}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (w : Lift D E) (π : Representation ℂ D.M V)

namespace Lift

/-- The unscaled Weyl operator obtained from a same-Levi integral
realizes the integral with the conjugated measure. -/
theorem realizes_normalizedOperator_one
    [MeasurableSpace (WeylQuotient D.N w.pullback.N 1)]
    [BorelSpace (WeylQuotient D.N w.pullback.N 1)]
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    {ν : Measure (WeylQuotient D.N w.pullback.N 1)} {μ : Measure w.domain}
    (hm : MeasurePreserving w.transports_pullback.quotient ν μ)
    {L : SameLeviFamily D.M π}
    (h : D.toLevi.Realizes w.pullback π ν (L D.toLevi w.pullback)) :
    w.Realizes π μ (w.normalizedOperator π L 1) := by
  intro f g
  obtain ⟨H, hH, hI⟩ := h f (w.rep⁻¹ * g)
  let q := w.transports_pullback.quotient
  refine ⟨fun y => H (q.symm y), ?_, ?_⟩
  · intro y
    let u : w.pullback.N := ⟨w.rep⁻¹ * y.val * w.rep, by
      apply (w.transports_pullback.radical _).mpr
      simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using y.property⟩
    have hy : q (Quotient.mk _ u) = Quotient.mk _ y := by
      rw [show q = w.transports_pullback.quotient from rfl, Transports.quotient_mk]
      congr 1
      apply Subtype.ext
      change w.rep * (w.rep⁻¹ * y.val * w.rep) * w.rep⁻¹ = y.val
      group
    dsimp only
    rw [← hy, Homeomorph.symm_apply_apply, hH]
    change D.eval π f (1⁻¹ * (w.rep⁻¹ * y.val * w.rep) * (w.rep⁻¹ * g)) = _
    congr 1
    group
  · change HasIntegral π μ _ ((1 : ℂ) • w.pullback.toParabolic.eval π
      (L D.toLevi w.pullback f) (w.rep⁻¹ * g))
    rw [one_smul, ← hm.map_eq]
    apply (hasIntegral_map_equiv_iff (ρ := π) q.toMeasurableEquiv ν _ _).mpr
    change HasIntegral π ν (fun y => H (q.symm (q y))) _
    simpa only [Homeomorph.symm_apply_apply] using hI

end Lift

namespace Conjugator

variable (ε : Conjugator D F)

/-- Undo source translation, including the change of presentation on the target. -/
def untranslate (T : (D.ind π).IntertwiningMap (E.ind (w.act π))) :
    (F.ind (ε.toLift.act π)).IntertwiningMap (E.ind ((ε.residual w).act (ε.toLift.act π))) :=
  (E.map ((ε.factor w).align π).symm).comp (T.comp (ε.left π).symm.toIntertwiningMap)

theorem translate_untranslate (T : (D.ind π).IntertwiningMap (E.ind (w.act π))) :
    ε.translate w π (ε.untranslate w π T) = T := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  change E.map ((ε.factor w).align π)
    (E.map ((ε.factor w).align π).symm (T ((ε.left π).symm (ε.left π f)))) = T f
  rw [Representation.Equiv.symm_apply_apply]
  apply Subtype.ext
  apply Subtype.ext
  funext g
  exact ((ε.factor w).align π).apply_symm_apply _

theorem realizes_untranslate
    [MeasurableSpace (ε.residual w).domain] [BorelSpace (ε.residual w).domain]
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    {m : Measure (ε.residual w).domain} {μ : Measure w.domain}
    (hm : MeasurePreserving (ε.quotient w) m μ)
    {T : (D.ind π).IntertwiningMap (E.ind (w.act π))} (h : w.Realizes π μ T) :
    (ε.residual w).Realizes (ε.toLift.act π) m (ε.untranslate w π T) := by
  intro f g
  let v := (ε.left π).symm f
  have hv : ε.left π v = f := (ε.left π).apply_symm_apply f
  obtain ⟨H, hH, hI⟩ := h v g
  refine ⟨fun y => H (ε.quotient w y), ?_, ?_⟩
  · intro y
    dsimp only
    rw [ε.quotient_mk w, hH, ← hv, left_eval]
    congr 1
    simp only [residual, mul_inv_rev, inv_inv]
    group
  · have ht := ε.translate_eval w π (ε.untranslate w π T) v g
    rw [translate_untranslate, hv] at ht
    rw [← ht]
    apply (hasIntegral_comp_continuousMulEquiv_iff π ε.toLift.levi.symm m _ _).mpr
    rw [← hm.map_eq] at hI
    exact (hasIntegral_map_equiv_iff (ρ := π) (ε.quotient w).toMeasurableEquiv m H _).mp hI

end Conjugator
end Langlands.Endoscopy.GenericIntertwining
