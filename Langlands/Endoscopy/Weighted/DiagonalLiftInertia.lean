import Langlands.Endoscopy.Weighted.DiagonalIntegralLift

/-! # Triviality of inertia at regular reductions of the diagonal lift -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel.FiniteLift
open Nonstandard
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000

private theorem fixed_regular {D : BasedDatum} {S : Set D.I} {K : Type*} [Field K]
    {Y : ToralPoint D K} (hr : ToralRegular Y) (hW : IsUnit (Nat.card D.datum.weylGroup : K))
    {w : D.X ≃ₗ[ℤ] D.X} (hw : w ∈ leviWeyl D S) (he : ∀ χ, Y (w χ) = Y χ) : w = 1 :=
  ToralGaloisAction.unique hr hW (r := 1) (S := S) (T := S) ⟨w, hw, (mul_one w).symm⟩
    ⟨1, one_mem _, (mul_one _).symm⟩ he

private theorem residue_fixed {C H : Type*} [CommRing C] [Group H] [MulSemiringAction H C]
    {q : Ideal C} [q.IsPrime] {τ : H} (hτ : τ ∈ q.inertia H) (z : C) :
    algebraMap C q.ResidueField (τ • z) = algebraMap C q.ResidueField z := by
  rw [← sub_eq_zero, ← map_sub, Ideal.algebraMap_residueField_eq_zero]
  exact Ideal.mem_inertia.mp hτ z

private theorem residue_unit {k A C : Type*} [Field k] [CommRing A] [CommRing C]
    [Algebra k A] [Algebra A C] (q : Ideal C) [q.IsPrime] {m : ℕ} (hm : IsUnit (m : k)) :
    IsUnit (m : q.ResidueField) := by
  let f := (algebraMap C q.ResidueField).comp ((algebraMap A C).comp (algebraMap k A))
  simpa only [map_natCast] using hm.map f

private def residueMap {C : Type*} [CommRing C] (q : Ideal C) [q.IsPrime] :
    C →+* q.ResidueField := algebraMap C q.ResidueField

private theorem residue_ne_zero {C : Type*} [CommRing C] (q : Ideal C) [q.IsPrime] (c : C) :
    residueMap q c ≠ 0 ↔ c ∉ q := not_congr Ideal.algebraMap_residueField_eq_zero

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

variable (q : @Ideal (integralClosure (B.twist.P.rationalPatch true) U.T)
    (inferInstance : CommRing _).toCommSemiring.toSemiring) [q.IsPrime]

/-- The reduction at a prime of the normalization of the first chart. -/
def reductionAt : ToralPoint D q.ResidueField :=
  U.lift.reduction (residueMap q)

theorem reductionAt_regular_iff : ToralRegular (U.reductionAt q) ↔
    ∀ i, U.lift.integralVector (D.datum.root i) ∉ q :=
  forall_congr' fun i => residue_ne_zero q (U.lift.integralVector (D.datum.root i))

theorem inertia_fixes {τ : Gal(U.T/E)} (hτ : τ ∈ q.inertia Gal(U.T/E)) (χ : D.X) :
    U.reductionAt q ((U.coverWeyl τ).val χ) = U.reductionAt q χ :=
  U.lift.reduction_action (residueMap q) (τ := τ) (residue_fixed hτ) χ

/-- Over the cover field, regular reduction forces trivial inertia. -/
theorem inertia_eq_bot (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))
    (hr : ToralRegular (U.reductionAt q)) : q.inertia Gal(U.T/E) = ⊥ := by
  apply eq_bot_iff.mpr
  intro τ hτ
  change τ = 1
  apply U.coverWeyl_injective
  rw [map_one]
  apply Subtype.ext
  exact fixed_regular hr (residue_unit (A := B.twist.P.rationalPatch true) q hW)
    (U.coverWeyl τ).property (U.inertia_fixes q hτ)

end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel.FiniteLift
