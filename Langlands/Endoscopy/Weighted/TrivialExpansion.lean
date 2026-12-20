import Langlands.Endoscopy.Weighted.LiftExpansion
import Langlands.Endoscopy.Weighted.CentralProjection.ParameterTowerProof

/-! # Inverting the full elliptic expansion for a trivial Levi datum -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CentralProjection.CorootSystem

universe u v
variable {I : Type u} {T : Type v} [CommGroup T] [Finite I] {M : Set I}
  (D : CorootSystem I T)

theorem finiteLifts (M : Set I) : D.HasFiniteLifts M := (parameterTower.{u,v,0}.1 D M).1

abbrev ellipticFintype (R : Node M) : Fintype (D.lifts R).inducedElliptic := by
  letI := D.finiteLifts M R
  exact Fintype.ofFinite _

attribute [local instance] ellipticFintype

/-- The trivial-datum sum at a node, containing its identity parameter. -/
def reconstruct (S : Node M → ℂ) (R : Node M) : ℂ :=
  (D.lifts R).expand (fun q => S (D.child R q.val))

/-- Split off the identity parameter and keep every proper lift with its multiplicity. -/
theorem reconstruct_eq (S : Node M → ℂ) (R : Node M) :
    let K := D.tower (D.finiteLifts M)
    D.reconstruct S R = S R + ∑ q : K.proper R, (K.index R q : ℂ)⁻¹ * S (K.child R q) := by
  classical
  let K := D.tower (D.finiteLifts M)
  have e := ((parameterTower.{u,v,0}.1 D M).2 R).1
  have hb : (D.lifts R).induced (D.parameters R).base = (D.lifts R).fixedG := by
    change D.center (D.child R (D.parameters R).base).val = D.center R.val
    rw [e]
  let b := (D.lifts R).trivialLift hb
  have base : D.child R b.val = R := e
  have coeff (q : (D.lifts R).inducedElliptic) :
      ((D.lifts R).coefficient q : ℂ) = ((D.lifts R).ambientIndex q : ℂ)⁻¹ := by
    have h : (D.lifts R).leviIndex = 1 := Subgroup.relIndex_self _
    rw [EndoscopicLifts.coefficient, h, Nat.cast_one, one_div, Rat.cast_inv, Rat.cast_natCast]
  have idx : (D.lifts R).ambientIndex b = 1 := by
    change (D.center R.val).relIndex (D.center (D.child R b.val).val) = 1
    rw [base, Subgroup.relIndex_self]
  have hm (q : (D.lifts R).inducedElliptic) :
      q ∈ Finset.univ.erase b ↔ q.val ≠ (D.parameters R).base := by
    rw [Finset.mem_erase, and_iff_left (Finset.mem_univ _)]
    exact not_congr Subtype.ext_iff
  let : Fintype (D.Proper R) := K.finite R
  simp only [reconstruct, EndoscopicLifts.expand]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), coeff, idx, base, Nat.cast_one, inv_one,
    one_mul, Finset.sum_subtype _ hm]
  exact congrArg (S R + ·) (Finset.sum_congr rfl fun q _ => congrArg (· * S (D.child R q.val.val)) (coeff q.val))

theorem reconstruct_stable (J : Node M → ℂ) :
    D.reconstruct ((D.tower (D.finiteLifts M)).stable J) = J := by
  funext R
  rw [reconstruct_eq]
  exact ((D.tower (D.finiteLifts M)).trivial_expansion J R).symm

/-- It suffices to reconstruct the ordinary values on a family closed under
proper elliptic lifts. -/
theorem stable_of_reconstruct (W : Node M → Prop)
    (closed : ∀ R, W R → ∀ q : D.Proper R, W (D.child R q.val.val))
    (J S : Node M → ℂ) (hs : ∀ R, W R → D.reconstruct S R = J R) :
    ∀ R, W R → (D.tower (D.finiteLifts M)).stable J R = S R := by
  let K := D.tower (D.finiteLifts M)
  intro R
  induction R using WellFounded.induction (measure K.dim).wf with
  | h R ih =>
    intro hw
    change K.stable J R = S R
    rw [K.stable_eq, ← hs R hw, D.reconstruct_eq]
    have e : (∑ q : K.proper R, (K.index R q : ℂ)⁻¹ * K.stable J (K.child R q)) =
        ∑ q : K.proper R, (K.index R q : ℂ)⁻¹ * S (K.child R q) := by
      refine Finset.sum_congr rfl fun q _ => congrArg ((K.index R q : ℂ)⁻¹ * ·) ?_
      exact ih (K.child R q) (K.decrease R q) (closed R hw q)
    rw [e]
    exact add_sub_cancel_right _ _

end Langlands.Endoscopy.Weighted.CentralProjection.CorootSystem
