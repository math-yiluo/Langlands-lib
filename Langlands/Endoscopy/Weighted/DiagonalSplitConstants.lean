import Langlands.Endoscopy.Weighted.DiagonalInfinityLift
import Langlands.Endoscopy.Weighted.DiagonalFrobenius
import Langlands.Endoscopy.Weighted.AuxiliaryMonodromy
import Langlands.GroupScheme.FiniteFieldTorsorPoint.PointDescent
import Mathlib.FieldTheory.AlgebraicClosure

/-! # The field of constants of the finite toral lift -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo InvariantCoordinates MvPolynomial Langlands.Galois.FiniteField
open scoped ValuativeRel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

universe u

private theorem constants_of_residue {k A L : Type*} [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Field L] [Algebra A L] [Algebra k L] [IsScalarTower k A L]
    (φ : integralClosure A L →+* AlgebraicClosure k)
    (h : ∀ a, φ a = φ a ^ Nat.card k) : algebraicClosure k L = ⊥ := by
  let _ := Fintype.ofFinite k
  let C := algebraicClosure k L
  let f : C →+* integralClosure A L := (C.val.toRingHom).codRestrict
    (integralClosure A L).toSubring (fun x => (mem_algebraicClosure_iff'.mp x.property).tower_top)
  apply eq_bot_iff.mpr
  intro x hx
  let y : C := ⟨x,hx⟩
  have he : y ^ Nat.card k = y := by
    apply (φ.comp f).injective
    rw [map_pow]
    exact (h _).symm
  apply IntermediateField.mem_bot.mpr
  apply GroupScheme.FiniteFieldTorsorPoint.mem_range_algebraMap_of_pow_card_eq
  rw [← Nat.card_eq_fintype_card]
  exact congrArg Subtype.val he

namespace DiagonalPencil
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} [NeZero n] (P : DiagonalPencil k K n)

private theorem rational_marking : ∃ r : P.rationalPatch false →ₐ[k] k,
    ∀ x, algebraMap k K (r x) = (P.markedPoint false).residue x := by
  let i := Algebra.ofId k K
  have h (x : P.rationalPatch false) : P.marked false x ∈ i.range := by
    apply mem_range_of_arithmetic_fixed (k := k)
    rw [P.frobenius_marked, show P.multiplier false = 1 by rfl, map_one]
    rfl
  let e := AlgEquiv.ofInjective i i.injective
  let b := (P.marked false).codRestrict i.range h
  exact ⟨e.symm.toAlgHom.comp b, fun x => congrArg Subtype.val (e.apply_symm_apply (b x))⟩

/-- Evaluation over the base field on the marked branch of the covering chart at infinity. -/
def rationalMarking : P.rationalPatch false →ₐ[k] k := P.rational_marking.choose

theorem rationalMarking_spec (x : P.rationalPatch false) :
    algebraMap k K (P.rationalMarking x) = (P.markedPoint false).residue x :=
  P.rational_marking.choose_spec x

end DiagonalPencil

namespace LeviQuotientChart
variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {P : RootDatum ι U V}
    [Finite ι] [Module.Free ℤ U] [Module.Finite ℤ U]
    {D : BasedDatum} {S : Set D.I} {C : LeviQuotientChart D S P}
    {k : Type u} [Field k] [Finite k]

/-- The regular fibre above a split point consists entirely of rational lifts. -/
theorem split_fibre {Z : ToralPoint D k} (hZ : ToralRegular Z)
    (hW : IsUnit (Nat.card D.datum.weylGroup : k))
    {Y : ToralPoint D (AlgebraicClosure k)}
    (hY : C.point k Y = (Algebra.ofId k (AlgebraicClosure k)).comp (C.point k Z)) :
    ToralRegular Y ∧ ∀ χ, Y χ ^ Nat.card k = Y χ := by
  let _ := Fintype.ofFinite k
  let j := Algebra.ofId k (AlgebraicClosure k)
  let X : ToralPoint D (AlgebraicClosure k) := j.toRingHom.toAddMonoidHom.toIntLinearMap.comp Z
  have hu : IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure k) := by
    simpa using hW.map j
  have hd : (j.comp (C.point k Z)) (rootDiscriminant k P) ≠ 0 := by
    rw [AlgHom.comp_apply, point_discriminant]
    exact (map_ne_zero_iff j j.injective).mpr (ToralPoint.leviProduct_ne_zero hZ)
  have ho := (C.regularFibres_of_unit k hu _ hd).2 X Y (C.point_comp j Z) hY
  obtain ⟨w, hw, rfl⟩ := toralOrbit_eq_iff.mp ho
  constructor
  · have hm := leviWeyl_le S hw
    rw [leviWeyl_univ] at hm
    obtain ⟨g, rfl⟩ := hm
    intro r
    obtain ⟨s, rfl⟩ := g.val.indexEquiv.surjective r
    change weylPoint g.val.weightEquiv X _ ≠ 0
    rw [weylPoint_root]
    exact (map_ne_zero_iff j j.injective).mpr (hZ s)
  · intro χ
    change j (Z (w.symm χ)) ^ Nat.card k = j (Z (w.symm χ))
    rw [← map_pow, Nat.card_eq_fintype_card, _root_.FiniteField.pow_card]

/-- In a faithful Weyl splitting field, a split regular specialization
has a rational lift to the normalization. -/
theorem rational_specialization {A E L : Type*} [CommRing A] [IsIntegrallyClosed A]
    [Algebra k A] [Field E] [Algebra A E] [IsFractionRing A E] [Field L] [Algebra E L]
    [Algebra k L] [Algebra A L] [IsScalarTower A E L] [IsScalarTower k A L] [IsGalois E L]
    (hW : IsUnit (Nat.card D.datum.weylGroup : k))
    {Z : ToralPoint D k} (hZ : ToralRegular Z)
    {b : toralInvariants k P →ₐ[k] A} {X : ToralPoint D L}
    (hX : C.point k X = (IsScalarTower.toAlgHom k A L).comp b)
    (r : A →ₐ[k] k) (hr : r.comp b = C.point k Z)
    (w : Gal(L/E) →* leviWeyl D S) (hw : Function.Injective w)
    (ha : ∀ τ χ, X ((w τ).val χ) = τ (X χ)) :
    ∃ φ : integralClosure A L →+* AlgebraicClosure k,
      (∀ a, φ a = φ a ^ Nat.card k) ∧
      ∀ x, φ (algebraMap A (integralClosure A L) x) = algebraMap k _ (r x) := by
  have hs : Function.Surjective r.toRingHom := fun c => ⟨algebraMap k A c, r.commutes c⟩
  obtain ⟨φ, σ, hφ⟩ := exists_residue_frobenius E L r.toRingHom hs
  let j := Algebra.ofId k (AlgebraicClosure k)
  obtain ⟨Y, hY, hXY⟩ := specialize hX (j.comp r) φ hφ.1
  have hy : C.point k Y = j.comp (C.point k Z) := by rw [hY, ← hr]; rfl
  obtain ⟨hreg, hfix⟩ := split_fibre hZ hW hy
  have hu : IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure k) := by
    simpa using hW.map j
  have ht := hXY.twist (f := fun z => z ^ Nat.card k) (w := (w σ).val⁻¹)
    hφ.2 (fun χ => (ha σ χ).symm)
  have hσ : σ = 1 := by
    apply hw
    rw [map_one]
    apply Subtype.ext
    apply toralRegular_free _ hreg hu (S := S) _ (w σ).property
    exact fun χ => (ht χ).symm.trans (hfix χ)
  refine ⟨φ, fun a => ?_, hφ.1⟩
  simpa only [hσ, one_smul] using hφ.2 a

end LeviQuotientChart
namespace RootInduction.DiagonalModel.FiniteLift
variable {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}
    {F E : Type u} [Field F] [Field E]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E] [Algebra B.k F]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (U : B.FiniteLift F E x)

local notation "A" => B.twist.P.rationalPatch false
local notation "j₀" => B.twist.P.otherChart (by decide : false ≠ true) E

variable {Z : ToralPoint D (SeparableClosure Q)} {N m : ℕ} {J : B.Jet Z N}
    (hx : J.Sections m x)

include hx in
/-- The splitting field has no new constants, by specialization at the split marking. -/
theorem constant_field (hW : IsUnit (Nat.card D.datum.weylGroup : B.k)) :
    algebraicClosure B.k U.T = ⊥ := by
  let := (j₀).toAlgebra
  have := B.twist.P.otherChart_fraction (by decide : false ≠ true) E
  have : IsScalarTower A E U.T := IsScalarTower.of_algebraMap_eq' rfl
  let r := B.twist.P.rationalMarking
  let y := fun i => B.twist.P.sectionComponent false (x i)
  let b : toralInvariants B.k R.endoscopicDatum →ₐ[B.k] A :=
    (aeval y).comp B.data.T.equiv.symm.toAlgHom
  have hb (i) : b (B.data.T.equiv (X i)) = y i := by simp [b]
  have hX : R.endoscopicChart.point B.k (U.infinityVector m) =
      (IsScalarTower.toAlgHom B.k A U.T).comp b := by
    rw [U.infinityVector_image hx]
    apply point_ext B.data.T
    intro i
    rw [B.twist.P.genericPoint_generator, AlgHom.comp_apply, hb]
    rfl
  have he (i) : r (y i) = R.endoscopicChart.point B.k B.data.split (B.data.T.equiv (X i)) := by
    apply (algebraMap B.k B.K).injective
    exact (B.twist.P.rationalMarking_spec (y i)).trans (hx.split i)
  have hy : r.comp b = R.endoscopicChart.point B.k B.data.split := by
    apply point_ext B.data.T
    intro i
    rw [AlgHom.comp_apply, hb, he]
  obtain ⟨φ, hφ, _⟩ := LeviQuotientChart.rational_specialization hW B.data.regular
    hX r hy U.coverWeyl U.coverWeyl_injective (U.infinityVector_action m)
  exact constants_of_residue φ hφ

end RootInduction.DiagonalModel.FiniteLift
end Langlands.Endoscopy.Weighted
