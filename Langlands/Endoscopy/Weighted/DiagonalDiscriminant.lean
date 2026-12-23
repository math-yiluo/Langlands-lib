import Langlands.Endoscopy.Weighted.DiagonalOpenSections

/-! # The ambient discriminant in Levi generator coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LeviQuotientChart
open Nonstandard Ngo InvariantCoordinates MvPolynomial

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {P : RootDatum ι U V}
    {D : BasedDatum} {S : Set D.I} (C : LeviQuotientChart D S P)
    (k : Type*) [Field k] {K : Type*} [Field K] [Algebra k K]

private theorem fixed (f : toralInvariants k D.datum) (w : leviWeyl D S) :
    leviAction k S w f.val = f.val := by
  have h := leviWeyl_le S w.property
  rw [leviWeyl_univ] at h
  obtain ⟨a, ha⟩ := h
  change a.val.weightEquiv = w.val at ha
  change toralMap k w.val.toLinearMap f.val = f.val
  rw [← ha]
  exact f.property a

/-- Pullback from the ambient Weyl quotient to the Levi quotient. -/
def restrictInvariant : toralInvariants k D.datum →ₐ[k] toralInvariants k P :=
  ((C.functions k).toAlgHom.comp (toralInvariants k D.datum).val).codRestrict _
    (fun f => (C.invariant_iff k f.val).mp (fixed k f))

theorem restrictInvariant_val (f : toralInvariants k D.datum) :
    (C.restrictInvariant k f).val = C.functions k f.val := rfl

variable {C} {Γ : Type*} [Group Γ] {ρ : Γ →* D.datum.Aut} {δ : Γ →* P.Aut}

theorem MatchesAction.restrictInvariant (h : C.MatchesAction ρ δ) (γ : Γ)
    (f : toralInvariants k D.datum) :
    invariantTransport k P (δ γ) (C.restrictInvariant k f) =
      C.restrictInvariant k (invariantTransport k D.datum (ρ γ) f) := by
  obtain ⟨w, hw⟩ := h γ
  have he : (Ngo.toralTransport k P (δ γ)).comp (C.functions k).toAlgHom =
      (C.functions k).toAlgHom.comp ((leviAction k S w).comp
        (Ngo.toralTransport k D.datum (ρ γ))) := by
    apply toralAlgHom_ext
    intro χ
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, functions_linear,
      Ngo.toralTransport_linear, leviAction_linear, hw]
  apply Subtype.ext
  rw [invariantTransport_val, restrictInvariant_val, restrictInvariant_val]
  exact (DFunLike.congr_fun he f.val).trans
    (congrArg (C.functions k) (fixed k (invariantTransport k D.datum (ρ γ) f) w))

variable (C) {k} [Module.Free ℤ U] [Module.Finite ℤ U] (T : ToralGenerators k P)

/-- The product over all ambient roots, expressed in the polynomial Levi quotient. -/
def ambientDiscriminant : MvPolynomial (Fin (Module.finrank ℤ U)) k :=
  T.equiv.symm (C.restrictInvariant k (rootDiscriminant k D.datum))

theorem ambientDiscriminant_weight :
    IsWeightedHomogeneous T.degree (C.ambientDiscriminant T) (Nat.card D.I) := by
  let := Fintype.ofFinite D.I
  let B := Module.finBasis ℤ U
  rw [weighted_iff T B, ambientDiscriminant, T.equiv.apply_symm_apply,
    restrictInvariant_val, rootDiscriminant_val, map_prod, map_prod]
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Nat.card_eq_fintype_card]
    using IsHomogeneous.prod Finset.univ
      (fun i => toralCoordinates k B (C.functions k (toralLinear k (D.datum.root i))))
      (fun _ => 1) (fun i _ => by rw [functions_linear]; exact toralLinear_homogeneous B _)

theorem totalDegree_ambientDiscriminant :
    (C.ambientDiscriminant T).totalDegree ≤ Nat.card D.I := by
  apply Finset.sup_le
  intro d hd
  rw [← C.ambientDiscriminant_weight T (mem_support_iff.mp hd), Finsupp.weight_apply]
  exact Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (T.positive i)

theorem aeval_ambientDiscriminant [Fintype D.I] (x : ToralPoint D K) :
    aeval (fun i => C.point k x (T.equiv (X i))) (C.ambientDiscriminant T) =
      ∏ i, x (D.datum.root i) := by
  change InvariantCoordinates.point T _ (C.restrictInvariant k (rootDiscriminant k D.datum)) = _
  rw [point_values]
  change C.lift k x (C.functions k (rootDiscriminant k D.datum).val) = _
  simp only [rootDiscriminant_val, map_prod, functions_linear, lift_linear]

theorem aeval_ambientDiscriminant_ne_zero {x : ToralPoint D K} (hx : ToralRegular x) :
    aeval (fun i => C.point k x (T.equiv (X i))) (C.ambientDiscriminant T) ≠ 0 := by
  let := Fintype.ofFinite D.I
  rw [aeval_ambientDiscriminant]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hx i

variable {C}

theorem MatchesAction.ambientDiscriminant (h : C.MatchesAction ρ δ) (γ : Γ) :
    action T δ γ (C.ambientDiscriminant T) = C.ambientDiscriminant T := by
  rw [action_apply, LeviQuotientChart.ambientDiscriminant, T.equiv.apply_symm_apply,
    MatchesAction.restrictInvariant k h, invariantTransport_discriminant]

end Langlands.Endoscopy.Weighted.LeviQuotientChart

namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Nonstandard Ngo InvariantCoordinates MvPolynomial

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {P : RootDatum ι U V}
    {D : BasedDatum} {S : Set D.I} {C : LeviQuotientChart D S P}
    [Module.Free ℤ U] [Module.Finite ℤ U] (T : ToralGenerators k P)
    {ρ : rootsOfUnity n K →* D.datum.Aut} {δ : rootsOfUnity n K →* P.Aut}

omit [Finite k] [Finite K] in
theorem inOpen_ambientDiscriminant_iff (h : C.MatchesAction ρ δ)
    (w : Fin (Module.finrank ℤ U) → K) :
    InOpen T δ (C.ambientDiscriminant T) w ↔ aeval w (C.ambientDiscriminant T) ≠ 0 := by
  simp only [InOpen, h.ambientDiscriminant T, forall_const]

end Langlands.Endoscopy.Weighted.DiagonalPencil
