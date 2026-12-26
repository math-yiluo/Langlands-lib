import Langlands.Endoscopy.Weighted.DiagonalSimpleRamification
import Langlands.Endoscopy.Weighted.DiagonalSimpleValuation

/-! # Inertia for sections transverse to the reduced discriminant -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
open Nonstandard Ngo MvPolynomial
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000

private theorem split_simple {C : Type*} [CommRing C] (p : Ideal C) [hp : p.IsPrime]
    (a b : C) (h : a * b ∉ p ^ 2) :
    a * b ∉ p ∨ (SimpleZeroAt p a ∧ b ∉ p) ∨ (a ∉ p ∧ SimpleZeroAt p b) := by
  by_cases ha : a ∈ p
  · refine Or.inr (Or.inl ⟨⟨ha, fun h' => h (Ideal.mul_mem_right b _ h')⟩, ?_⟩)
    intro hb
    exact h (sq p ▸ Ideal.mul_mem_mul ha hb)
  by_cases hb : b ∈ p
  · exact Or.inr (Or.inr ⟨ha, hb, fun h' => h (Ideal.mul_mem_left _ a h')⟩)
  exact Or.inl (fun h' => (hp.mem_or_mem h').elim ha hb)

universe u v
variable {D : BasedDatum} {Γ : Type v} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair}
    {r : TameResultant B.k D.datum R.endoscopicDatum}

/-- The complementary factor of the reduced discriminant on the cover chart. -/
def chartResultant (B : R.DiagonalModel π n) (r : TameResultant B.k D.datum R.endoscopicDatum)
    (x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair) : B.twist.P.rationalPatch true :=
  aeval (fun i => B.twist.P.sectionComponent true (x i)) (R.resultantPolynomial B.data.T r)

theorem chartDiscriminant_eq : B.chartDiscriminant r x =
    B.chartEndoscopicDiscriminant x * B.chartResultant r x := by
  unfold chartDiscriminant chartEndoscopicDiscriminant chartResultant reducedDiscriminant
  rw [map_mul]

theorem Transverse.chart_cases (hs : Transverse.{u,v,u} B r x)
    (p : Ideal (B.twist.P.rationalPatch true)) [p.IsMaximal] (ht : B.twist.P.parameter true ∉ p) :
    B.chartDiscriminant r x ∉ p ∨
    (SimpleZeroAt p (B.chartEndoscopicDiscriminant x) ∧ B.chartResultant r x ∉ p) ∨
    (B.chartEndoscopicDiscriminant x ∉ p ∧ SimpleZeroAt p (B.chartResultant r x)) := by
  have h : B.chartDiscriminant r x ∉ p ^ 2 := DiagonalPencil.SimpleSections.simpleAway hs p ht
  rw [chartDiscriminant_eq] at h ⊢
  exact split_simple p _ _ h

namespace FiniteLift
variable {F E : Type u} [Field F] [Field E]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E] [Algebra B.k F]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (U : B.FiniteLift F E x)

variable (q : @Ideal (integralClosure (B.twist.P.rationalPatch true) U.T)
    (inferInstance : CommRing _).toCommSemiring.toSemiring) [q.IsMaximal]

/-- At an unmarked closed point the lift either has regular reduction, has
nontrivial even inertia at an endoscopic zero, or has trivial inertia at a
complementary zero. -/
theorem transverse_cases (hs : Transverse.{u,v,u} B r x)
    (ht : B.twist.P.parameter true ∉ chartContraction q)
    (hW : IsUnit (Nat.card D.datum.weylGroup : B.k)) :
    (ToralRegular (U.reductionAt q) ∧ q.inertia Gal(U.T/E) = ⊥) ∨
    (SimpleZeroAt (chartContraction q) (B.chartEndoscopicDiscriminant x) ∧
      B.chartResultant r x ∉ chartContraction q ∧ q.inertia Gal(U.T/E) ≠ ⊥ ∧
      Even (chartRamificationIdx q)) ∨
    (B.chartEndoscopicDiscriminant x ∉ chartContraction q ∧
      SimpleZeroAt (chartContraction q) (B.chartResultant r x) ∧
      q.inertia Gal(U.T/E) = ⊥ ∧ chartRamificationIdx q = 1) := by
  rcases hs.chart_cases (chartContraction q) ht with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨(U.regular_iff_discriminant q r).mpr h, U.inertia_of_discriminant q r hW h⟩
  · exact Or.inr (Or.inl ⟨ha, hb, U.inertia_ne_bot_of_simple q ha, U.even_ramification_of_simple q ha⟩)
  · exact Or.inr (Or.inr ⟨ha, hb, U.inertia_of_endoscopic q hW ha, U.ramification_of_endoscopic q hW ha⟩)

theorem transverse_inertia_iff (hs : Transverse.{u,v,u} B r x)
    (ht : B.twist.P.parameter true ∉ chartContraction q)
    (hW : IsUnit (Nat.card D.datum.weylGroup : B.k)) :
    q.inertia Gal(U.T/E) = ⊥ ↔ B.chartEndoscopicDiscriminant x ∉ chartContraction q := by
  refine ⟨fun hi ha => ?_, U.inertia_of_endoscopic q hW⟩
  rcases hs.chart_cases (chartContraction q) ht with h | ⟨ha', _⟩ | ⟨ha', _⟩
  · rw [chartDiscriminant_eq] at h
    exact h (Ideal.mul_mem_right _ _ ha)
  · exact U.inertia_ne_bot_of_simple q ha' hi
  · exact ha' ha

end FiniteLift
end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
