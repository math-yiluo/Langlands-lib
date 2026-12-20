import Langlands.Endoscopy.GenericIntertwining.BlockTestProduct

/-! # Weyl integrals for a lift carrying the full parabolic -/

noncomputable section

open MeasureTheory

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] {U : Subgroup G}
  {D P : Parabolic G} {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- A lift which carries the radical onto the target radical has a one-point quotient. -/
theorem Conjugator.subsingleton_domain (e : Conjugator D P) : Subsingleton e.toLift.domain := by
  constructor
  intro x y
  induction x using Quotient.inductionOn with
  | h a =>
    induction y using Quotient.inductionOn with
    | h b =>
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      suffices h : ∀ n : P.N, n ∈ (movedRadical D.N e.rep).subgroupOf P.N from h _
      intro n
      change e.rep⁻¹ * (n : G) * e.rep⁻¹⁻¹ ∈ D.N
      rw [e.radical]
      simp only [inv_inv, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]
      exact n.property

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]

/-- For a probability measure on the quotient the integral is left translation. -/
theorem Conjugator.eq_left_of_realizes (e : Conjugator D P) (π : Representation ℂ D.M V)
    (hM : IsClosed (D.M : Set G)) (hπ : IsSmooth π)
    [MeasurableSpace e.toLift.domain] {μ : Measure e.toLift.domain} [IsProbabilityMeasure μ]
    {J : (D.ind π).IntertwiningMap (P.ind (e.toLift.act π))} (hJ : e.toLift.Realizes π μ J) :
    J = (e.left π).toIntertwiningMap := by
  let := e.subsingleton_domain
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨H, hH, ht⟩ := hJ f g
  refine ht.unique (Plancherel.StandardIntertwining.compactCofinal hM) hπ ?_
  have he : H = fun _ => D.eval π f (e.rep⁻¹ * g) := by
    funext x
    rw [Subsingleton.elim x (Quotient.mk _ (1 : P.N)), hH]
    simp
  rw [he]
  intro ℓ
  exact ⟨integrable_const _, by rw [integral_const, probReal_univ, one_smul]; rfl⟩

variable [MeasurableSpace G]

/-- Read the target cell on the source of left translation. The domain and its
measure stay fixed and the long representative is multiplied on the right. -/
def JacquetCell.pullback (c : JacquetCell U) (g : G) : JacquetCell U where
  opp := c.opp.comap (MulAut.conj g).toMonoidHom
  long := c.long * g
  domain := c.domain
  mem_domain n := by
    rw [c.mem_domain]
    change _ ↔ g * ((c.long * g)⁻¹ * n * (c.long * g)) * g⁻¹ ∈ c.opp
    have he : g * ((c.long * g)⁻¹ * n * (c.long * g)) * g⁻¹ = c.long⁻¹ * n * c.long := by group
    rw [he]
  le := c.le
  μ := c.μ
  haar := c.haar

theorem JacquetCell.integrand_left (c : JacquetCell U) (χ : U →* ℂˣ)
    (e : Conjugator D P) (π : Representation ℂ D.M V) (ω : Module.Dual ℂ V) (f : D.sections π) :
    c.integrand χ P (e.toLift.act π) ω (e.left π f) =
      (c.pullback e.rep).integrand χ D π ω f := by
  funext n
  simp only [integrand, pullback, Conjugator.left_eval, mul_inv_rev, mul_assoc]
  rfl

/-- Identity coefficient on a step carrying the entire parabolic, including
the case where there are no inversions in the signed ordering. -/
theorem Conjugator.coefficient_one (e : Conjugator D P) (π : Representation ℂ D.M V)
    (hM : IsClosed (D.M : Set G)) (hπ : IsSmooth π)
    [MeasurableSpace e.toLift.domain] {μ : Measure e.toLift.domain} [IsProbabilityMeasure μ]
    {J : (D.ind π).IntertwiningMap (P.ind (e.toLift.act π))} (hJ : e.toLift.Realizes π μ J)
    (c : JacquetCell U) (χ : U →* ℂˣ) (ω : Module.Dual ℂ V)
    {Ω : Whittaker.functionals U χ (D.ind π)}
    {Ω' : Whittaker.functionals U χ (P.ind (e.toLift.act π))}
    (h : ∀ f, (c.pullback e.rep).HasIntegral χ D π ω f (Ω.val f))
    (h' : ∀ f, c.HasIntegral χ P (e.toLift.act π) ω f (Ω'.val f)) :
    Lift.Segment.Coefficient (w := e.toLift) ⟨π, J, Ω, Ω'⟩ 1 := by
  intro f
  change 1 * Ω'.val (J f) = Ω.val f
  rw [one_mul, e.eq_left_of_realizes π hM hπ hJ]
  have he := (h' (e.left π f)).2
  rw [c.integrand_left] at he
  exact he.symm.trans (h f).2

end Langlands.Endoscopy.GenericIntertwining
