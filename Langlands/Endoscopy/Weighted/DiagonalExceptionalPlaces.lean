import Langlands.Endoscopy.Weighted.DiagonalLowerDiscriminant
import Langlands.Endoscopy.Weighted.DiagonalClosedBranch
import Mathlib.RingTheory.DedekindDomain.Factorization

/-! # Exceptional places for a diagonal section -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
open Nonstandard Ngo InvariantCoordinates MvPolynomial DiagonalPencil LocalField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 15000

universe u v
variable {D : BasedDatum} {Γ : Type v} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {E : RootInduction ρ σ S M}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ} {r : ℕ} [NeZero r] (B : E.DiagonalModel π r)
    {Z : ToralPoint D (SeparableClosure F)} {N m : ℕ} {J : B.Jet Z N}
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (hx : J.Sections m x)

/-- The discriminant support on the first quotient chart with the retained place removed. -/
def exceptionalPlaces (hx : J.Sections m x) : Set (Ideal (B.twist.P.deckFixed true)) :=
  {q | q.IsMaximal ∧ B.lowerDiscriminant true hx ∈ q ∧
    q ≠ (B.twist.P.markedPoint true).basePlace}

private theorem finite_ideals_containing {A : Type*} [CommRing A] [IsDedekindDomain A]
    {a : A} (ha : a ≠ 0) : {q : Ideal A | a ∈ q}.Finite := by
  let I := Ideal.span ({a} : Set A)
  have hi : I ≠ 0 := mt Ideal.span_singleton_eq_bot.mp ha
  let := UniqueFactorizationMonoid.fintypeSubtypeDvd I hi
  refine (Set.finite_range (Subtype.val : {q : Ideal A // q ∣ I} → Ideal A)).subset ?_
  intro q hq
  exact ⟨⟨q, Ideal.dvd_iff_le.mpr (q.span_singleton_le_iff_mem.mpr hq)⟩, rfl⟩

variable {B}

theorem exceptionalPlaces_finite (hl : B.Liftable J) : (B.exceptionalPlaces hx).Finite :=
  (finite_ideals_containing (lowerDiscriminant_ne_zero hx hl)).subset fun _ h => h.2.1

theorem parameter_notMem_of_exceptional {q : Ideal (B.twist.P.deckFixed true)}
    (hq : q ∈ B.exceptionalPlaces hx) : B.twist.P.fixedParameter true ∉ q := by
  intro ht
  exact lowerDiscriminant_unit_on_fibre hx ⟨hq.1, ht⟩ (.inl hq.2.2) hq.2.1

namespace ClosedBranch
variable {p : ℕ} {s : Bool} {Q : Ideal (B.twist.P.rationalPatch s)} [Q.IsMaximal]
    (C : B.ClosedBranch p s Q) (R : TameResultant B.k D.datum E.endoscopicDatum)

/-- A zero of the ambient discriminant downstairs detects precisely positive order
of the reduced discriminant on the branch. -/
theorem positive_iff :
    0 < algebraicExtensionAddValuation C.K (SeparableClosure C.K)
      (aeval (C.toBranch.values x) (E.reducedDiscriminant B.data.T R)) ↔
    B.lowerDiscriminant s hx ∈ Q.under (B.twist.P.deckFixed s) := by
  let y := fun i => B.twist.P.sectionComponent s (x i)
  rw [C.toBranch.polynomial]
  change 0 < algebraicExtensionAddValuation C.K (SeparableClosure C.K)
      (C.realization.chart (aeval y (E.reducedDiscriminant B.data.T R))) ↔
    aeval y (E.endoscopicChart.ambientDiscriminant B.data.T) ∈ Q
  rw [← C.realization.centre]
  constructor
  · intro h
    have hd : E.reducedDiscriminant B.data.T R ∣ E.endoscopicChart.ambientDiscriminant B.data.T := by
      rw [E.ambientDiscriminant_factorization B.data.T R, reducedDiscriminant]
      exact ⟨(-1) ^ R.half.card * E.resultantPolynomial B.data.T R, by ring⟩
    obtain ⟨g, hg⟩ := hd
    rw [hg, map_mul]
    exact Q.mul_mem_right _ h
  · intro h
    apply Ideal.IsPrime.mem_of_pow_mem (inferInstance : Q.IsPrime) 2
    rw [← map_pow, E.reducedDiscriminant_sq B.data.T R, map_mul, map_mul]
    exact Q.mul_mem_right _ (Q.mul_mem_right _ h)

theorem valuation_zero (h : B.lowerDiscriminant s hx ∉ Q.under (B.twist.P.deckFixed s)) :
    algebraicExtensionAddValuation C.K (SeparableClosure C.K)
      (aeval (C.toBranch.values x) (E.reducedDiscriminant B.data.T R)) = 0 := by
  refine le_antisymm (not_lt.mp (mt (C.positive_iff hx R).mp h)) ?_
  rw [C.toBranch.polynomial]
  exact C.toBranch.integral _

variable {q : Ideal (B.twist.P.deckFixed true)} {U : Ideal (B.twist.P.rationalPatch true)}
    [U.IsMaximal] (A : B.ClosedBranch p true U)

theorem valuation_zero_outside (ho : q = U.under (B.twist.P.deckFixed true))
    (hm : q.IsMaximal) (hn : q ≠ (B.twist.P.markedPoint true).basePlace)
    (he : q ∉ B.exceptionalPlaces hx) :
    algebraicExtensionAddValuation A.K (SeparableClosure A.K)
      (aeval (A.toBranch.values x) (E.reducedDiscriminant B.data.T R)) = 0 := by
  subst q
  exact A.valuation_zero hx R (fun h => he ⟨hm, h, hn⟩)

theorem exceptional_order (ho : q = U.under (B.twist.P.deckFixed true))
    (he : q ∈ B.exceptionalPlaces hx) (ht : Transverse.{u,v,u} B R x) :
    let v := algebraicExtensionAddValuation A.K (SeparableClosure A.K)
      (aeval (A.toBranch.values x) (E.reducedDiscriminant B.data.T R))
    0 < v ∧ v ≤ 1 := by
  subst q
  exact ⟨(A.positive_iff hx R).mpr he.2.1, A.simple (parameter_notMem_of_exceptional hx he) ht⟩

variable {V : Ideal (B.twist.P.rationalPatch false)} [V.IsMaximal] (H : B.ClosedBranch p false V)

include hx in
theorem valuation_zero_at_infinity
    (hf : V.under (B.twist.P.deckFixed false) ∈ B.twist.P.zeroFibre false) :
    algebraicExtensionAddValuation H.K (SeparableClosure H.K)
      (aeval (H.toBranch.values x) (E.reducedDiscriminant B.data.T R)) = 0 :=
  H.valuation_zero hx R (lowerDiscriminant_unit_on_fibre hx hf (.inr rfl))

end ClosedBranch
end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
