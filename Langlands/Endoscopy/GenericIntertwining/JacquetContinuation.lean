import Langlands.Endoscopy.GenericIntertwining.JacquetStages

/-! # Continuing the Jacquet integral in stages -/

noncomputable section

open MeasureTheory

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.GenericIntertwining.Refinement

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [SecondCountableTopology G]
  {Q L U : Subgroup G} {D : OuterParabolic Q L U}
  [MeasurableSpace G] {V : Subgroup G} {Vi : Subgroup L}
  {E : Type v} [AddCommGroup E] [Module ℂ E]
  (S : Refinement D) (o : JacquetCell V) (χ : V →* ℂˣ)

/-- Continue only the inner functional. The outer variable still runs over
the actual Jacquet domain, with the inverse Whittaker character. -/
def outerIntegrand (A : SmoothRep.{0,u,v} ℂ S.M)
    (Ω : S.inside A →ₗ[ℂ] ℂ) (f : S.direct A) (y : o.domain) : ℂ :=
  Ω (S.slice A (o.long⁻¹ * y) f) * (χ (Subgroup.inclusion o.le y) : ℂ)⁻¹

/-- The remaining analytic hypotheses for the outer integral along a line.
They do not refer to the ambient Whittaker functional. -/
structure OuterConvergence (K : Subgroup G) (π : ℂ → Representation ℂ S.M E)
    (hπ : ∀ t, IsSmooth (π t))
    (Ω : ∀ t, S.inside (SmoothRep.of (π t) (hπ t)) →ₗ[ℂ] ℂ) (R : Set ℂ) : Prop where
  integrable : ∀ t ∈ R, ∀ f : S.ambientParabolic.sections (π t),
    Integrable (S.outerIntegrand o χ (SmoothRep.of (π t) (hπ t)) (Ω t) f) o.μ
  analytic : ∀ f : ∀ t, S.ambientParabolic.sections (π t), Flat S.ambientParabolic K π f →
    AnalyticOnNhd ℂ (fun t => ∫ y,
      S.outerIntegrand o χ (SmoothRep.of (π t) (hπ t)) (Ω t) (f t) y ∂o.μ) R

section Continuation

variable {S o χ} {K : Subgroup G} {π : ℂ → Representation ℂ S.M E}
  {hπ : ∀ t, IsSmooth (π t)}
  {Ω : ∀ t, S.inside (SmoothRep.of (π t) (hπ t)) →ₗ[ℂ] ℂ} {R A : Set ℂ}
  {c : JacquetCell V} {i : JacquetCell Vi} {ψ : Vi →* ℂˣ}
  {ω : Module.Dual ℂ E}
  {Λ : ∀ t, Whittaker.functionals V χ (S.ambientParabolic.ind (π t))}

local notation "B" t => SmoothRep.of (π t) (hπ t)

/-- The convergent source and target regions can be chosen separately. For
one side, only initial convergence of the inner and full integrals and
outer convergence up to the evaluation point are needed. -/
theorem OuterConvergence.isOuterJacquet [LocallyCompactSpace L] [BorelSpace G]
    [LocallyCompactSpace c.domain] [SFinite i.μ] [SFinite o.μ]
    (h : S.OuterConvergence o χ K π hπ Ω R)
    (p : JacquetCoordinates c o i) (hχ : p.Matches χ ψ) (hvol : p.Calibrated)
    (z : S.P) (hw : c.long = o.long * (i.long : G) * z)
    (hl : D.half i.long = 1) (hi : Jacquet.Localization.IsLimitOfCompactSubgroups i.domain)
    (hΛ : c.Continues χ S.ambientParabolic K π ω Λ R A)
    (hΩ : ∀ t ∈ A, ∀ φ : S.inside (B t),
      i.HasIntegral ψ S.innerParabolic (S.innerRep (B t)) (S.shiftFunctional (B t) z ω)
        φ (Ω t φ)) :
    IsOuterJacquet (S := S) (A := B 0) o.long (χ.comp (Subgroup.inclusion o.le)) o.μ
      (Ω 0) (Λ 0).val := by
  intro f₀
  refine ⟨h.integrable 0 hΛ.zero f₀, ?_⟩
  obtain ⟨f, hf, he⟩ := hΛ.lifts f₀
  have heq := hΛ.eval_zero hf (h.analytic f hf) (by
    intro t ht
    have hstep := S.isOuterJacquet_of_jacquet (B t) p hχ z hw hl hi hvol ω
      (Ω t) (Λ t).val (hΩ t ht) (hΛ.integral t ht)
    exact ⟨(hΛ.integral t ht (f t)).1,
      (hΛ.integral t ht (f t)).2.trans (hstep (f t)).2.symm⟩)
  rw [he] at heq
  exact heq.symm

end Continuation

section Comparison

variable (T : Refinement D) (w : Lift S.ambientParabolic T.ambientParabolic)
  (hw : w.rep ∈ L) (π : Representation ℂ S.M E) (hπ : IsSmooth π)

local notation "wL" => (Subtype.mk w.rep hw : L)
local notation "σ" => SmoothRep.of π hπ
local notation "τ" => SmoothRep.pullback w.levi.symm σ
local notation "qG" => WeylQuotient S.N T.N w.rep
local notation "qL" => WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) wL

/-- Transfer from the inner local coefficient to the ambient one at a point
where the two Weyl integrals converge. The Whittaker functionals need only
have their common outer formulas, which can be continued independently. -/
theorem coefficient_of_hasWeylIntegral [MeasurableSpace qG] [BorelSpace qG]
    [MeasurableSpace qL] [BorelSpace qL]
    (μ : Measure qG) (K : Subgroup L) [CompactSpace K] (hk : wL ∈ K)
    (hM : IsClosed (S.M : Set G)) (hT : Jacquet.Localization.IsLimitOfCompactSubgroups T.N)
    (J : (S.inside σ).representation.IntertwiningMap (T.inside τ).representation)
    (R : (S.ambientParabolic.ind π).IntertwiningMap (T.ambientParabolic.ind (w.act π)))
    (hJ : ∀ φ : S.inside σ, HasWeylIntegral (S.innerRep σ) (S.N.subgroupOf L)
      (T.N.subgroupOf L) wL (μ.map (S.weylQuotientEquiv T wL)) φ.1.1 1 ((J φ).1.1 1))
    (hR : ∀ (f : S.ambientParabolic.sections π) (x : G),
      HasWeylIntegral π S.N T.N w.rep μ (S.ambientParabolic.eval π f) x
        (T.ambientParabolic.eval (w.act π) (R f) x))
    (Ω : S.inside σ →ₗ[ℂ] ℂ) (Ω' : T.inside τ →ₗ[ℂ] ℂ)
    (Λ : Whittaker.functionals V χ (S.ambientParabolic.ind π))
    (Λ' : Whittaker.functionals V χ (T.ambientParabolic.ind (w.act π)))
    (h : IsOuterJacquet (S := S) (A := σ) o.long (χ.comp (Subgroup.inclusion o.le)) o.μ Ω Λ.val)
    (h' : IsOuterJacquet (S := T) (A := τ) o.long (χ.comp (Subgroup.inclusion o.le)) o.μ Ω' Λ'.val)
    (C : ℂ) (hC : ∀ φ, C * Ω' (J φ) = Ω φ) (f : S.ambientParabolic.sections π) :
    C * Λ'.val (R f) = Λ.val f := by
  have he := S.eq_induce_of_hasWeylIntegral T wL hT σ μ w.levi.symm K hk hM J R hJ hR
  have hv : R f = induce J f := congrArg (fun F => F f) he
  rw [hv]
  exact localCoefficient_induce h h' J C hC f

end Comparison

end Langlands.Endoscopy.GenericIntertwining.Refinement
