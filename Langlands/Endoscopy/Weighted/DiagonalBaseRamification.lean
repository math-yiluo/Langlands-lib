import Langlands.Endoscopy.Weighted.DiagonalTransverseRamification
import Langlands.Endoscopy.Weighted.DiagonalBranchList

/-! # Ramification over the diagonal quotient -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
open Nonstandard Ngo MvPolynomial
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000

section Normalization
variable {A L : Type*} [CommRing A] [Field L] [Algebra A L]
    (q : @Ideal (integralClosure A L) (inferInstance : CommRing _).toCommSemiring.toSemiring)
    (C : Type*) [CommRing C] [Algebra C A]

/-- Index over the lower chart via the composite map into the normalization. -/
def baseRamificationIdx : ℕ :=
  letI := ((algebraMap A (integralClosure A L)).comp (algebraMap C A)).toAlgebra
  q.ramificationIdx C

variable [IsDedekindDomain A] (E : Type*) [Field E] [Algebra A E]
    [IsFractionRing A E] [Algebra E L] [IsScalarTower A E L]

include E in
theorem baseRamificationIdx_tower :
    baseRamificationIdx q C = (chartContraction q).ramificationIdx C * chartRamificationIdx q := by
  have : Module.IsTorsionFree A L := by
    rw [Module.isTorsionFree_iff_algebraMap_injective, IsScalarTower.algebraMap_eq A E L]
    exact (algebraMap E L).injective.comp (IsFractionRing.injective A E)
  let := ((algebraMap A (integralClosure A L)).comp (algebraMap C A)).toAlgebra
  have : IsScalarTower C A (integralClosure A L) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Ideal.ramificationIdx_tower (R := C) (q.under A) q

end Normalization

universe u v
variable {D : BasedDatum} {Γ : Type v} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}
namespace FiniteLift
variable {F E : Type u} [Field F] [Field E]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E] [Algebra B.k F]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (U : B.FiniteLift F E x)

variable (q : @Ideal (integralClosure (B.twist.P.rationalPatch true) U.T)
    (inferInstance : CommRing _).toCommSemiring.toSemiring) [q.IsMaximal]

local notation "C" => B.twist.P.deckFixed true

theorem baseRamification_eq : baseRamificationIdx q C = chartRamificationIdx q := by
  rw [baseRamificationIdx_tower q C E, B.twist.P.deck_ramificationIdx true, one_mul]

theorem baseRamification_dvd : baseRamificationIdx q C ∣ Nat.card D.datum.weylGroup := by
  rw [U.baseRamification_eq q]
  exact U.ramification_dvd q

variable {Z : ToralPoint D (SeparableClosure Q)} {N m : ℕ} {J : B.Jet Z N}
    (hx : J.Sections m x) (r : TameResultant B.k D.datum R.endoscopicDatum)

include r in
theorem baseRamification_of_discriminant (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))
    (hd : B.lowerDiscriminant true hx ∉ (chartContraction q).under C) :
    baseRamificationIdx q C = 1 := by
  rw [U.baseRamification_eq q]
  apply U.ramification_of_endoscopic q hW
  intro he
  apply hd
  change (B.lowerDiscriminant true hx).val ∈ chartContraction q
  rw [lowerDiscriminant_apply, R.ambientDiscriminant_factorization B.data.T r, map_mul, map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ he)

include r in
theorem baseRamification_of_unlisted (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))
    (hm : (chartContraction q).under C ≠ (B.twist.P.markedPoint true).basePlace)
    (hd : (chartContraction q).under C ∉ B.exceptionalPlaces hx) :
    baseRamificationIdx q C = 1 := by
  apply U.baseRamification_of_discriminant q hx r hW
  exact fun h => hd ⟨Ideal.isMaximal_under_of_isIntegral_of_isMaximal _, h, hm⟩

/-- A ramified prime away from the marked place lies over a listed place.
For a transverse tuple the endoscopic factor has a simple zero there. -/
theorem ramified_listed {p : ℕ} (T : B.BranchList p hx)
    (hs : Transverse.{u,v,u} B r x) (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))
    (hm : (chartContraction q).under C ≠ (B.twist.P.markedPoint true).basePlace)
    (he : baseRamificationIdx q C ≠ 1) :
    (chartContraction q).under C ∈ T.places.map Subtype.val ∧
      SimpleZeroAt (chartContraction q) (B.chartEndoscopicDiscriminant x) ∧
      B.chartResultant r x ∉ chartContraction q ∧ Even (baseRamificationIdx q C) := by
  have hd : (chartContraction q).under C ∈ B.exceptionalPlaces hx := by
    by_contra h
    exact he (U.baseRamification_of_unlisted q hx r hW hm h)
  have ht : B.twist.P.parameter true ∉ chartContraction q := parameter_notMem_of_exceptional hx hd
  refine ⟨(T.mem_lower _).mpr hd, ?_⟩
  rw [U.baseRamification_eq q] at he ⊢
  rcases U.transverse_cases q hs ht hW with ⟨_, hi⟩ | ⟨ha, hb, _, hev⟩ | ⟨_, _, _, h⟩
  · exact (he (by rw [U.ramification_eq_card q, hi]; simp)).elim
  · exact ⟨ha, hb, hev⟩
  · exact (he h).elim

end FiniteLift
end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
