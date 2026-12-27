import Langlands.Endoscopy.Weighted.PairedTraceCenters
import Langlands.Endoscopy.Weighted.DiagonalFixedLattice
import Langlands.Endoscopy.Weighted.ToralDatumAction

/-! # Coinvariant relations of the generic toral lift -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard InvariantFrame
open scoped ValuativeRel RealInnerProductSpace
open private InvariantFrame.relations_iff from Langlands.Endoscopy.Weighted.RealCoroots
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16000

universe u
variable {D : BasedDatum} {Γ : Type*} [Group Γ] {ρ : Γ →* D.datum.Aut}
  {S : Set D.I} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {F L : Type*} [Field F] [Field L] [Algebra F L]
  {X : ToralPoint D L} {p : Gal(L/F) →* Γ}

namespace ToralGaloisAction
variable (A : ToralGaloisAction (ρ.comp p) S X)

private theorem cw_mul (a b : D.datum.Aut) (y : D.Y) :
    (a*b).coweightEquiv.symm y = a.coweightEquiv.symm (b.coweightEquiv.symm y) := by
  rw [RootPairing.Equiv.mul_eq_comp, RootPairing.Equiv.coweightEquiv_comp_toLin]
  rfl

private theorem cw_one (y : D.Y) : (1 : D.datum.Aut).coweightEquiv.symm y = y :=
  (LinearEquiv.symm_apply_eq _).mpr rfl

private theorem weyl_difference {a : D.datum.Aut}
    (ha : a ∈ Subgroup.closure (RootPairing.Equiv.reflection D.datum '' S)) (y : D.Y) :
    y - a.coweightEquiv.symm y ∈ centerRelations D ρ S := by
  induction ha using Subgroup.closure_induction generalizing y with
  | mem a ha =>
    obtain ⟨i, hi, rfl⟩ := ha
    have hh : (RootPairing.Equiv.reflection D.datum i).coweightEquiv.symm y =
        D.datum.coreflection i y := by
      apply (LinearEquiv.symm_apply_eq _).mpr
      exact ((D.datum.coreflection i).symm_apply_apply y).symm
    rw [hh]
    rw [RootPairing.coreflection_apply, sub_sub_cancel]
    exact (centerRelations D ρ S).zsmul_mem
      (Submodule.mem_sup_right (Submodule.subset_span ⟨i, hi, rfl⟩)) _
  | one =>
    rw [cw_one, sub_self]
    exact (centerRelations D ρ S).zero_mem
  | mul a b _ _ ha hb =>
    rw [cw_mul, ← sub_add_sub_cancel y (b.coweightEquiv.symm y)]
    exact (centerRelations D ρ S).add_mem (hb y) (ha _)
  | inv a _ ha =>
    have h := (centerRelations D ρ S).neg_mem (ha ((a⁻¹).coweightEquiv.symm y))
    rw [← cw_mul, mul_inv_cancel, cw_one, neg_sub] at h
    exact h

/-- Equations for the fixed dual torus of the corrected Galois action. -/
def coinvariants : AddSubgroup D.Y := centerRelations D A.datumAction ∅

theorem coinvariants_le : A.coinvariants ≤ centerRelations D ρ S := by
  apply show _ ≤ (centerRelations D ρ S).toIntSubmodule from sup_le (Submodule.span_le.mpr ?_)
    (Submodule.span_le.mpr ?_)
  · rintro _ ⟨g, y, rfl⟩
    let a := A.datumAction g * ((ρ.comp p) g)⁻¹
    have he : A.datumAction g = a * (ρ.comp p) g := (inv_mul_cancel_right _ _).symm
    rw [he, cw_mul]
    let z := (ρ (p g)).coweightEquiv.symm y
    change y - a.coweightEquiv.symm z ∈ centerRelations D ρ S
    rw [← sub_add_sub_cancel y z]
    exact (centerRelations D ρ S).add_mem
      (Submodule.mem_sup_left (Submodule.subset_span ⟨p g, y, rfl⟩))
      (weyl_difference (A.datumAction_coset g) z)
  · rintro _ ⟨i, hi, _⟩
    exact hi.elim

variable [Finite Γ]

theorem finite_datum_range : Finite A.datumAction.range := by
  let f : leviWeyl D S × Γ → D.X ≃ₗ[ℤ] D.X := fun x => x.1.val * (ρ x.2).weightEquiv
  let g : A.datumAction.range → Set.range f := fun a => ⟨a.val.weightEquiv, by
    obtain ⟨g, hg⟩ := a.property
    obtain ⟨w, hw, he⟩ := A.coset g
    exact ⟨(⟨w, hw⟩, p g), by rw [← hg, A.datumAction_weight, he]; rfl⟩⟩
  exact Finite.of_injective g (fun a b h => Subtype.ext
    (RootPairing.Equiv.weightHom_injective D.datum (congrArg Subtype.val h)))

theorem multiple_mem (hp : Function.Surjective p) (he : InvariantFrame ρ e)
    (helt : ∃ τ, IsLeviElliptic S (A.action τ)) {y : D.Y} (hy : y ∈ centerRelations D ρ S) :
    Nat.card A.datumAction.range • y ∈ A.coinvariants := by
  classical
  let := A.finite_datum_range
  let := Fintype.ofFinite A.datumAction.range
  let t (g : A.datumAction.range) := g.val.coweightEquiv.symm y
  let z := ∑ g, t g
  have hdiff : Nat.card A.datumAction.range • y - z ∈ A.coinvariants := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    apply AddSubgroup.sum_mem
    intro g _
    obtain ⟨τ, hτ⟩ := g.property
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨τ, y, by rw [hτ]⟩)
  have hz : D.datum.flip.toPerfPair z ∈ A.fixedCocharacters := by
    intro τ χ
    have hfix : (A.datumAction τ).coweightEquiv.symm z = z := by
      unfold z
      rw [map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft (A.datumAction.rangeRestrict τ)) _ _
        (fun g => (cw_mul (A.datumAction τ) g.val y).symm)
    change D.datum.toLinearMap (A.action τ χ) z = D.datum.toLinearMap χ z
    rw [← A.datumAction_weight, ← hfix, RootPairing.Equiv.toLinearMap_weightEquiv,
      LinearEquiv.apply_symm_apply, hfix]
  rw [A.fixedCocharacters_eq hp helt, mem_integralFixedFlat_iff e] at hz
  have hm : z ∈ centerRelations D ρ S := by
    simpa using (centerRelations D ρ S).sub_mem ((centerRelations D ρ S).nsmul_mem hy
      (Nat.card A.datumAction.range)) (A.coinvariants_le hdiff)
  have hv := (inner_self_eq_zero (𝕜 := ℝ)).mp
    ((InvariantFrame.relations_iff he S (vector e z)).mpr hz z hm)
  have hzero : z = 0 := by
    apply D.datum.flip.toPerfPair.injective
    ext χ
    have ht := eval_vector e z χ
    rw [hv, map_zero, LinearMap.zero_apply] at ht
    exact (Int.cast_eq_zero.mp ht.symm).trans (map_zero (D.datum.toLinearMap χ)).symm
  rwa [hzero, sub_zero] at hdiff

theorem finite_coinvariants (hp : Function.Surjective p) (he : InvariantFrame ρ e)
    (helt : ∃ τ, IsLeviElliptic S (A.action τ)) :
    A.coinvariants.IsFiniteRelIndex (centerRelations D ρ S) := by
  let B := centerRelations D ρ S
  have : AddGroup.FG B := Module.Finite.iff_addGroup_fg.mp
    (Module.Finite.of_injective B.subtype.toIntLinearMap Subtype.val_injective)
  rw [AddSubgroup.isFiniteRelIndex_iff_finiteIndex, AddSubgroup.finiteIndex_iff_finite_quotient]
  apply AddCommGroup.finite_of_fg_isAddTorsion
  intro q
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  let := A.finite_datum_range
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨Nat.card A.datumAction.range, Nat.card_pos, ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  exact A.multiple_mem hp he helt x.property

end ToralGaloisAction

namespace RootInduction.DiagonalModel.GenericLift
variable [Finite Γ] {σ : Γ →* D.datum.Aut} {M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}
    {K E N : Type*} [Field K] [Field E] [Field N]
    [Algebra (B.twist.P.deckFixed true) K] [IsFractionRing (B.twist.P.deckFixed true) K]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra K E] [IsScalarTower (B.twist.P.deckFixed true) K E]
    [Algebra K N] [Algebra E N] [IsScalarTower K E N] [Normal K N]
    [Algebra B.k N] [Algebra (B.twist.P.rationalPatch true) N]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (G : B.GenericLift K E N x)
    {ι W : Type*} [PartialOrder ι] [OrderBot ι] [AddCommGroup W]

/-- The fixed torus equations of a generic lift have finite index in the
relations for the endoscopic Levi. -/
def ellipticRelations (he : InvariantFrame ρ e) (P : CenterPresentation ι D.Y W)
    (hP : P.relations ⊥ = centerRelations D ρ S) : P.EllipticRelations where
  equations := G.descent.coinvariants
  le := hP.symm ▸ G.descent.coinvariants_le
  finiteIndex := by
    rw [hP]
    obtain ⟨τ, _, hτ⟩ := G.elliptic
    exact G.descent.finite_coinvariants (B.projection_surjective K E N) he ⟨_, hτ⟩

end RootInduction.DiagonalModel.GenericLift
end Langlands.Endoscopy.Weighted
