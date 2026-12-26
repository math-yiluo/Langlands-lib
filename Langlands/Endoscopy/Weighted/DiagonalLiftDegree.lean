import Langlands.Endoscopy.Weighted.DiagonalFiniteLift
import Langlands.Endoscopy.Weighted.DiagonalJetSections

/-! # Weyl bounds for the degree of a finite diagonal lift -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel.FiniteLift
open Nonstandard
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000

universe u
variable {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}
    {F E : Type u} [Field F] [Field E]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E] [Algebra B.k F]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (U : B.FiniteLift F E x)

instance galois_cover : IsGalois E U.T := IsGalois.tower_top_of_isGalois F E U.T
instance finite_cover : FiniteDimensional E U.T := Module.Finite.right F E U.T

theorem action_mem_leviWeyl (τ : Gal(U.T/E)) :
    U.lift.descent.action (τ.restrictScalars F) ∈ leviWeyl D S := by
  obtain ⟨w, hw, e⟩ := U.lift.descent.coset (τ.restrictScalars F)
  change U.lift.descent.action (τ.restrictScalars F) = w * (RootPairing.Equiv.weightHom D.datum)
    (ρ (B.projection F E U.T (τ.restrictScalars F))) at e
  rwa [e, B.projection_cover, map_one, map_one, mul_one]

/-- On the cover the Galois action is by the endoscopic Levi Weyl group. -/
def coverWeyl : Gal(U.T/E) →* leviWeyl D S :=
  (U.lift.descent.action.comp (AlgEquiv.restrictScalarsHom F)).codRestrict
    (leviWeyl D S) U.action_mem_leviWeyl

theorem coverWeyl_apply (τ : Gal(U.T/E)) :
    (U.coverWeyl τ).val = U.lift.descent.action (τ.restrictScalars F) := rfl

theorem coverWeyl_injective : Function.Injective U.coverWeyl := by
  apply (injective_iff_map_eq_one U.coverWeyl).mpr
  intro τ hτ
  have h : U.lift.descent.action (τ.restrictScalars F) = 1 := congrArg Subtype.val hτ
  exact AlgEquiv.restrictScalars_injective F (U.faithful (τ.restrictScalars F) h τ.commutes)

theorem cover_finrank_dvd : Module.finrank E U.T ∣ Nat.card (leviWeyl D S) := by
  rw [← IsGalois.card_aut_eq_finrank]
  exact Subgroup.card_dvd_of_injective U.coverWeyl U.coverWeyl_injective

theorem finrank_dvd : Module.finrank F U.T ∣ n * Nat.card D.datum.weylGroup := by
  have := B.twist.P.deck_finiteDimensional true F E
  rw [← Module.finrank_mul_finrank F E U.T, B.twist.P.deck_finrank true F E]
  exact Nat.mul_dvd_mul_left _ (U.cover_finrank_dvd.trans (leviWeyl_card_dvd S))

theorem finrank_unit (hW : IsUnit (Nat.card D.datum.weylGroup : B.k)) :
    IsUnit (Module.finrank F U.T : B.k) := by
  have hn := B.twist.P.deck_card_unit
  rw [B.twist.P.primitive.card_rootsOfUnity] at hn
  apply isUnit_of_dvd_unit (Nat.cast_dvd_cast U.finrank_dvd)
  rw [Nat.cast_mul]
  exact hn.mul hW

theorem galois_order_unit (hW : IsUnit (Nat.card D.datum.weylGroup : B.k)) :
    IsUnit (Nat.card Gal(U.T/F) : B.k) := by
  rw [IsGalois.card_aut_eq_finrank]
  exact U.finrank_unit hW

end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel.FiniteLift
