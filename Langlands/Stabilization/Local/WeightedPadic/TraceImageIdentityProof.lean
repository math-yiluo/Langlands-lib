import Langlands.Stabilization.Local.WeightedPadic.TraceImageDescent
import Langlands.Stabilization.Local.WeightedPadic.InductionGenerationIdentity

/-! # Full-group induction along the entire imaginary torus -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open HarishChandraSchwartz Generation.FullGroup
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (M : SourceSpace F)

/-- Identity on distributions is induction for the measured full-group chart. -/
theorem isInduction_id : IsInduction.{u} (levi M) LinearMap.id := by
  intro B _ _ Γ d _ τ _ R P hR hP s
  let C := heightCoordinates (Weighted.twistedHeight M.α) d 0
  let χ := heightCharacter C.linear s
  have hop : IsOpen (χ.ker : Set (rationalPoints M.G)) :=
    C.loc {x | Units.mk0 (phase x s) (Complex.exp_ne_zero _) = 1}
  let A := evaluation d τ
  have ev (f : sections (levi M) d τ 0) : (R s f).val 1 = A f :=
    hR s f 1 (Subgroup.one_mem _)
  have factor (g : rationalPoints M.G) : inducingFactor (levi M) d s g = (χ g : ℂ) := by
    have hr (m) : (levi M).L.chart.root m = 1 := rfl
    have hh : (Weighted.twistedHeight M.α).height g =
        (Weighted.twistedHeight M.α).linear (Additive.ofMul g) := zero_add _
    rw [inducingFactor, hr, hr, hh]
    change ((1 : NNReal) : ℂ) / ((1 : NNReal) : ℂ) * (χ g : ℂ) = _
    simp
  have he (g : rationalPoints M.G) : A.toLinearMap.comp (P.ρ s g) =
      (Langlands.twist χ τ.π.representation g).comp A.toLinearMap := by
    apply LinearMap.ext
    intro f
    change A (P.ρ s g f) = (χ g : ℂ) • τ.π.representation g (A f)
    rw [← ev, hP.1, one_mul, ← ev f, ← factor]
    have h := (R s f).property.2 g 1 1
    change (R s f).val (g * 1 * 1) = _ at h
    simpa only [mul_one] using h
  let E := Representation.Equiv.mk A he
  have ha : E.toLinearEquiv.conj (P.origin s) = τ.A.toLinearMap := by
    apply LinearMap.ext
    intro v
    obtain ⟨f,rfl⟩ := A.surjective v
    change A (P.origin s (A.symm (A f))) = τ.A (A f)
    rw [A.symm_apply_apply, ← ev, ← ev f]
    have heq : (1 : rationalPoints M.G) * 1 =
        (rationalTwist M.α).right ((levi M).L.chart.j 1) 1 := by
      rw [TwistedSpace.right_one, mul_one]; rfl
    have ho := hP.2 s 1 f 1 1 1 heq
    have hz : (Weighted.twistedHeight M.α).height 1 = 0 := by
      change 0 + (Weighted.twistedHeight M.α).linear 0 = 0
      rw [map_zero, add_zero]
    have hr : (levi M).L.chart.root 1 = 1 := rfl
    simpa [hr,hz,phase] using ho
  have hh := BaseChange.twistedDistribution_eq_of_equivalent M.D.dg (P.admissible s)
    ((isAdmissible_twist_iff χ τ.π.representation hop).mpr τ.admissible) E (P.origin s)
  rw [ha] at hh
  have hz : C.origin = 0 := by
    change (0 : Γ) + d 0 = 0
    simp
  change imaginaryTrace C.linear C.loc C.origin M.D.dg τ.π.representation
    τ.admissible τ.A.toLinearMap s = _
  unfold imaginaryTrace
  rw [hz, show phase (0 : Γ) s = 1 by simp [phase], one_smul]
  exact hh

/-- The inducing tests include the original irreducible trace and all its twists. -/
theorem identityInduction : IdentityInductionStatement.{u} := by
  intro F _ _ _ _ _ M hM a ha B _ _ Γ d hd τ hτ
  have hi := twistedInduction.{u,0,0} (levi M) d τ hM hd
  obtain ⟨R,hR,_⟩ := hi.1
  obtain ⟨P,hP,_⟩ := (hi.2 R hR).1
  have he : τ.traceAt d = inducingTrace (M := M) P :=
    funext (isInduction_id M d hd τ hτ R P hR hP)
  rw [he]
  exact ha (levi M) hM d hd τ hτ R P hR hP

end Langlands.Stabilization.Local.WeightedPadic.TraceImage
