import Langlands.Endoscopy.Weighted.DiagonalInfinityLift
import Langlands.Endoscopy.Weighted.DiagonalBaseRamification

/-! # Unramifiedness of the finite lift over the fibre at infinity -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
open Nonstandard Ngo InvariantCoordinates MvPolynomial
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000

section Reduction
variable {A L : Type*} [CommRing A] [Field L] [Algebra A L]
    (q : @Ideal (integralClosure A L) (inferInstance : CommRing _).toCommSemiring.toSemiring)
    [q.IsPrime] {D : BasedDatum} (z : D.X →+ integralClosure A L)

/-- Reduction of an additive character evaluation on the normalization. -/
def normalizedReduction : ToralPoint D q.ResidueField :=
  ((algebraMap (integralClosure A L) q.ResidueField).toAddMonoidHom.comp z).toIntLinearMap

theorem normalizedReduction_regular [Fintype D.I] {a : A} (ha : a ∉ chartContraction q)
    (he : algebraMap A L a = ∏ i, (z (D.datum.root i) : L)) :
    ToralRegular (normalizedReduction (D := D) q z) := by
  have eq : algebraMap A (integralClosure A L) a = ∏ i, z (D.datum.root i) := by
    apply Subtype.ext
    change algebraMap A L a = (integralClosure A L).val (∏ i, z (D.datum.root i))
    rw [map_prod]
    exact he
  rw [chartContraction, Ideal.mem_under, eq, Ideal.IsPrime.prod_mem_iff] at ha
  intro i hi
  exact ha ⟨i, Finset.mem_univ _, Ideal.algebraMap_residueField_eq_zero.mp hi⟩

theorem inertia_of_regular_reduction {k E : Type*} [Field k] [Algebra k A]
    [Field E] [Algebra A E] [Algebra E L] [IsScalarTower A E L]
    {S : Set D.I} (w : Gal(L/E) →* leviWeyl D S) (hw : Function.Injective w)
    (he : ∀ τ χ, (z ((w τ).val χ) : L) = τ (z χ : L))
    (hW : IsUnit (Nat.card D.datum.weylGroup : k))
    (hr : ToralRegular (normalizedReduction (D := D) q z)) : q.inertia Gal(L/E) = ⊥ := by
  let f := (algebraMap (integralClosure A L) q.ResidueField).comp
    ((algebraMap A (integralClosure A L)).comp (algebraMap k A))
  have hu : IsUnit (Nat.card D.datum.weylGroup : q.ResidueField) := by
    simpa only [map_natCast] using hW.map f
  apply eq_bot_iff.mpr
  intro τ hτ
  change τ = 1
  apply hw
  rw [map_one]
  apply Subtype.ext
  apply toralRegular_free _ hr hu (S := S) _ (w τ).property
  intro χ
  have hz : z ((w τ).val χ) = τ • z χ := Subtype.ext (he τ χ)
  change algebraMap (integralClosure A L) q.ResidueField (z ((w τ).val χ)) =
    algebraMap (integralClosure A L) q.ResidueField (z χ)
  rw [hz, ← sub_eq_zero, ← map_sub, Ideal.algebraMap_residueField_eq_zero]
  exact Ideal.mem_inertia.mp hτ _

end Reduction

namespace FiniteLift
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
    (q : @Ideal (integralClosure (B.twist.P.rationalPatch false) U.T)
      (inferInstance : CommRing _).toCommSemiring.toSemiring) [q.IsMaximal]
    {Z : ToralPoint D (SeparableClosure Q)} {N m : ℕ} {J : B.Jet Z N}
    (hx : J.Sections m x)

local notation "A" => B.twist.P.rationalPatch false
local notation "C" => B.twist.P.deckFixed false
local notation "j₀" => B.twist.P.otherChart (by decide : false ≠ true) E

theorem infinity_regular (hf : (chartContraction q).under C ∈ B.twist.P.zeroFibre false) :
    ToralRegular (normalizedReduction (D := D) q (U.infinityIntegral hx)) := by
  let _ := Fintype.ofFinite D.I
  have hd : (B.lowerDiscriminant false hx).val ∉ chartContraction q :=
    lowerDiscriminant_unit_on_fibre hx hf (.inr rfl)
  apply normalizedReduction_regular _ _ hd
  rw [lowerDiscriminant_apply]
  let y := fun i => B.twist.P.sectionComponent false (x i)
  change IsScalarTower.toAlgHom B.k A U.T (aeval y _) = _
  rw [comp_aeval_apply]
  exact R.aeval_ambientDiscriminant B.data.T (U.infinityVector_image hx)

include hx in
theorem infinity_inertia (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))
    (hf : (chartContraction q).under C ∈ B.twist.P.zeroFibre false) :
    letI := (j₀).toAlgebra
    letI : IsScalarTower A E U.T := IsScalarTower.of_algebraMap_eq' rfl
    q.inertia Gal(U.T/E) = ⊥ := by
  let := (j₀).toAlgebra
  have : IsScalarTower A E U.T := IsScalarTower.of_algebraMap_eq' rfl
  exact inertia_of_regular_reduction q (U.infinityIntegral hx) U.coverWeyl U.coverWeyl_injective
    (U.infinityVector_action m) hW (U.infinity_regular q hx hf)

include hx in
theorem ramification_at_infinity (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))
    (hf : (chartContraction q).under C ∈ B.twist.P.zeroFibre false) :
    chartRamificationIdx q = 1 ∧ baseRamificationIdx q C = 1 := by
  let := (j₀).toAlgebra
  have := B.twist.P.otherChart_fraction (by decide : false ≠ true) E
  have : IsScalarTower A E U.T := IsScalarTower.of_algebraMap_eq' rfl
  have := B.twist.P.finite_deck_residue false (chartContraction q)
  have hr : chartRamificationIdx q = 1 := by
    rw [chartRamificationIdx_eq_card q E, U.infinity_inertia q hx hW hf]
    simp
  rw [baseRamificationIdx_tower q C E, B.twist.P.deck_ramificationIdx false, one_mul]
  exact ⟨hr, hr⟩

end FiniteLift
end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
