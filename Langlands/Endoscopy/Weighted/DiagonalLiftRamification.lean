import Langlands.Endoscopy.Weighted.DiagonalEndoscopicInertia
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! # Ramification indices of the normalized cover chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
open Nonstandard
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000

section Normalization
variable {A L : Type*} [CommRing A] [Field L] [Algebra A L]
    (q : @Ideal (integralClosure A L) (inferInstance : CommRing _).toCommSemiring.toSemiring)

/-- Ramification index of a prime of the normalization over the cover chart. -/
def chartRamificationIdx : ℕ := q.ramificationIdx A

instance [q.IsMaximal] : (chartContraction q).IsMaximal :=
  Ideal.isMaximal_under_of_isIntegral_of_isMaximal q

variable [IsDedekindDomain A] (E : Type*) [Field E] [Algebra A E]
    [IsFractionRing A E] [Algebra E L] [IsScalarTower A E L] [FiniteDimensional E L]
    [IsGalois E L] [q.IsMaximal]

theorem chartRamificationIdx_eq_card [Finite (chartContraction q).ResidueField] :
    chartRamificationIdx q = Nat.card (q.inertia Gal(L/E)) := by
  have : Module.Finite A (integralClosure A L) :=
    IsIntegralClosure.finite A E L (integralClosure A L)
  have : IsFractionRing (integralClosure A L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension A E L (integralClosure A L)
  have : IsGaloisGroup Gal(L/E) A (integralClosure A L) :=
    IsGaloisGroup.of_isFractionRing _ _ _ E L
  have : Module.IsTorsionFree A L := by
    rw [Module.isTorsionFree_iff_algebraMap_injective, IsScalarTower.algebraMap_eq A E L]
    exact (algebraMap E L).injective.comp (IsFractionRing.injective A E)
  have : Finite (q.under A).ResidueField := ‹Finite (chartContraction q).ResidueField›
  rw [chartRamificationIdx, Ideal.card_inertia_eq_ramificationIdxIn (q.under A) q,
    Ideal.ramificationIdxIn_eq_ramificationIdx _ q Gal(L/E)]

end Normalization

universe u
variable {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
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

theorem ramification_eq_card : chartRamificationIdx q = Nat.card (q.inertia Gal(U.T/E)) := by
  have := B.twist.P.finite_deck_residue true (chartContraction q)
  exact chartRamificationIdx_eq_card q E

theorem ramification_dvd : chartRamificationIdx q ∣ Nat.card D.datum.weylGroup := by
  rw [U.ramification_eq_card q]
  exact (q.inertia Gal(U.T/E)).card_subgroup_dvd_card.trans
    ((Subgroup.card_dvd_of_injective U.coverWeyl U.coverWeyl_injective).trans
      (leviWeyl_card_dvd S))

theorem ramification_unit (hW : IsUnit (Nat.card D.datum.weylGroup : B.k)) :
    IsUnit (chartRamificationIdx q : B.k) :=
  isUnit_of_dvd_unit (map_dvd (Nat.castRingHom B.k) (U.ramification_dvd q)) hW

theorem ramification_of_endoscopic (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))
    (hr : B.chartEndoscopicDiscriminant x ∉ chartContraction q) : chartRamificationIdx q = 1 := by
  rw [U.ramification_eq_card q, U.inertia_of_endoscopic q hW hr]
  simp

end FiniteLift
end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
