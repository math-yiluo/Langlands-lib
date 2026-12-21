import Langlands.Endoscopy.GenericIntertwining.WeylProductMeasure
import Langlands.Endoscopy.GenericIntertwining.BlockTestProduct
import Langlands.Representation.Plancherel.StandardIntertwiningGroupTransport

/-! # Returning a maximal step to its prescribed target parabolic -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.GenericIntertwining.Conjugator

open MeasureTheory HarmonicAnalysis.SmoothWeakIntegral Plancherel.StandardIntertwining Aubert.General

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D E F : Parabolic G} {a : Lift D E} {w : Lift D F}
    (b : Conjugator E F) (p : LiftProduct a b.toLift w)
    {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- Move the target quotient by the actual conjugating element. -/
def targetQuotient : a.domain ≃ₜ w.domain :=
  ambientEquivQuotient (Continuous.innerConjugationEquiv b.rep) p.mem_moved b.radical

/-- Left translation on the target followed by the inducing-space map of the
central discrepancy. -/
def targetMap (π : Representation ℂ D.M V) :
    (E.ind (a.act π)).IntertwiningMap (F.ind (w.act π)) :=
  (F.map (p.align π)).comp (b.left (a.act π)).toIntertwiningMap

theorem targetMap_eval (π : Representation ℂ D.M V) (f : E.sections (a.act π)) (x : G) :
    F.eval (w.act π) (b.targetMap p π f) x =
      p.correction π (E.eval (a.act π) f (b.rep⁻¹ * x)) := rfl

variable (π : Representation ℂ D.M V)
    [MeasurableSpace a.domain] [BorelSpace a.domain] [MeasurableSpace w.domain] [BorelSpace w.domain]
    {μ : Measure a.domain} {ν : Measure w.domain}
    {J : (D.ind π).IntertwiningMap (E.ind (a.act π))}
    {R : (D.ind π).IntertwiningMap (F.ind (w.act π))}

/-- Conjugate the integration variable and apply the same central correction
to the integrand and its weak integral. -/
theorem realizes_target (hJ : a.Realizes π μ J) :
    w.Realizes π (μ.map (b.targetQuotient p)) ((b.targetMap p π).comp J) := by
  intro f x
  obtain ⟨H, hH, hI⟩ := hJ f (b.rep⁻¹ * x)
  let c := b.targetQuotient p
  let e := GroupTransport.subgroupEquiv (Continuous.innerConjugationEquiv b.rep) b.radical
  refine ⟨fun q => p.correction π (H (c.symm q)), ?_, ?_⟩
  · intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    have hc : (Quotient.mk _ (e z) : w.domain) = c (Quotient.mk _ z) := rfl
    dsimp only
    rw [hc, c.symm_apply_apply, hH, ← p.correction_eval π]
    have hz : (e z).val = b.rep * z.val * b.rep⁻¹ := rfl
    rw [hz, p.rep]
    change D.eval π f _ = D.eval π f (((b.rep * a.rep * (p.z : G))⁻¹ * _) * x)
    congr 1
    group
  · apply (hasIntegral_map_equiv_iff (ρ := π) c.toMeasurableEquiv μ _ _).mpr
    change HasIntegral π μ (fun q => p.correction π (H (c.symm (c q))))
      (p.correction π (E.eval (a.act π) (J f) (b.rep⁻¹ * x)))
    simp only [Homeomorph.symm_apply_apply]
    exact hI.map (p.correction π)

/-- Uniqueness identifies a separately specified target operator. -/
theorem eq_target (hM : IsClosed (D.M : Set G)) (hπ : IsSmooth π)
    (hp : MeasurePreserving (b.targetQuotient p) μ ν)
    (hJ : a.Realizes π μ J) (hR : w.Realizes π ν R) : R = (b.targetMap p π).comp J := by
  have h := b.realizes_target p π hJ
  rw [hp.map_eq] at h
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext x
  obtain ⟨H, hH, hI⟩ := hR f x
  exact hI.unique (compactCofinal hM) hπ ((hasWeylIntegral_iff_of_formula H hH).mp (h f x))

/-- The target functional is pulled back through both translation and correction. -/
theorem target_coefficient {N : Subgroup G} {χ : N →* ℂˣ}
    (hM : IsClosed (D.M : Set G)) (hπ : IsSmooth π)
    (hp : MeasurePreserving (b.targetQuotient p) μ ν)
    (hJ : a.Realizes π μ J) (hR : w.Realizes π ν R)
    (Ω : Whittaker.functionals N χ (D.ind π)) (Ω' : Whittaker.functionals N χ (F.ind (w.act π)))
    (C : ℂ) (h : (⟨π, J, Ω, Whittaker.functionalsComap (b.targetMap p π) Ω'⟩ :
      a.Segment χ V).Coefficient C) : (⟨π, R, Ω, Ω'⟩ : w.Segment χ V).Coefficient C := by
  rw [b.eq_target p π hM hπ hp hJ hR]
  exact h

end Langlands.Endoscopy.GenericIntertwining.Conjugator
