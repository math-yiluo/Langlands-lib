import Langlands.Endoscopy.Real.RealEllipticCorootStatement

/-! # Lifting Weyl corrections in the neutral twisted sign centralizer -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EllipticPlanes EllipticInvolution EllipticComponent EllipticLattice
  EllipticConnected EllipticOddRoots EllipticCoroot Matrix.SpecialLinearGroup

namespace EllipticOddWeyl

variable {m : ℕ} {r : PairSigns m}

theorem neutral_id (r : PairSigns m) : id ∈ neutral r :=
  mem_connectedComponentIn (show id ∈ elements r from ⟨1,rfl⟩)

theorem neutral_mul {f g : Pairs m → Pairs m} (hf : f ∈ neutral r) (hg : g ∈ neutral r) :
    f ∘ g ∈ neutral r := by
  let R : (Pairs m → Pairs m) → Pairs m → Pairs m := fun u => u ∘ g
  have hc : Continuous R := continuous_pi fun x => continuous_apply (g x)
  have hr : R '' elements r ⊆ elements r := by
    obtain ⟨v,hv⟩ := connectedComponentIn_subset _ _ hg
    rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
    exact ⟨u * v, by unfold R; rw [← hv]; rfl⟩
  unfold neutral at *
  rw [connectedComponentIn_eq hg]
  exact connectedComponentIn_mono _ hr
    (hc.continuousOn.mapsTo_connectedComponentIn (show id ∈ elements r from ⟨1,rfl⟩) hf)

theorem ordinary_mul (a b : Fin m → ℂˣ) (x : Pairs m) :
    ordinary (a * b) x = ordinary a (ordinary b x) := by
  have h : includeOrdinary (a * b) = includeOrdinary a * includeOrdinary b := by
    funext i
    cases i <;> simp [includeOrdinary]
  rw [ordinary, h, scale_mul]
  rfl

theorem ordinary_smul (a : Fin m → ℂˣ) (c : ℂ) (x : Pairs m) :
    ordinary a (c • x) = c • ordinary a x := map_smul (scale _) c x

theorem unipotent_scale (a : Fin m → ℂˣ) (X : EllipticCoroot.End m) (z : ℂ)
    (h : ∀ x, ordinary a (X x) = z • X (ordinary a x)) (t : ℂ) (x : Pairs m) :
    ordinary a (unipotent X t x) = unipotent X (z * t) (ordinary a x) := by
  have hadd (x y : Pairs m) : ordinary a (x + y) = ordinary a x + ordinary a y :=
    map_add (scale _) _ _
  simp only [unipotent, hadd, ordinary_smul, h, map_smul, smul_smul]
  rw [mul_comm t z, show t ^ 2 / 2 * (z * z) = (z * t) ^ 2 / 2 by ring]

def n (a : ℂˣ) : EllipticCoroot.SL := transvection zero_ne_one a.val *
  transvection one_ne_zero (-(a⁻¹).val) * transvection zero_ne_one a.val

theorem n_diag (a : ℂˣ) : n a = diag2 a.val a.ne_zero * n 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [n, diag2_coe, transvection_coe, mul_add, add_mul, Matrix.mul_apply, Fin.sum_univ_two]

def character (o : Roots r) (a : Fin m → ℂˣ) : ℂˣ :=
  evaluate (includeOrdinary a) (vector (r := r) 1 (.inr o))

def reflect (o : Roots r) (a : Fin m → ℂˣ) :=
  a / (fun i => character o a ^ coroot o i)

namespace Lift

variable {o : Roots r} {φ : EllipticCoroot.SL →* centralizer r} (h : RankOne o φ)

include h

theorem upper (a : Fin m → ℂˣ) (t : ℂ) (x : Pairs m) :
    ordinary a ((φ (transvection zero_ne_one t)).val x) =
      (φ (transvection zero_ne_one ((character o a).val * t))).val (ordinary a x) := by
  rw [h.upper, h.upper, unipotent_scale a (E o) (character o a).val
    (fun x => eigenvector (r := r) (.inr (.inr o)) a x)]

theorem lower (a : Fin m → ℂˣ) (t : ℂ) (x : Pairs m) :
    ordinary a ((φ (transvection one_ne_zero t)).val x) =
      (φ (transvection one_ne_zero (((character o a)⁻¹).val * t))).val (ordinary a x) := by
  rw [h.lower, h.lower]
  apply unipotent_scale
  intro y
  have he := eigenvector (r := r) (.inr (.inl o)) a y
  simp only [EllipticOddRoots.weight, Sum.elim_inr, vector] at he
  unfold F character
  simp only [LinearMap.smul_apply]
  rw [ordinary_smul, vector, evaluate_neg, inv_inv]
  change _ • ordinary a ((generator (r := r) (.inr (.inl o))).val y) = _
  rw [he, smul_comm]
  rfl

theorem normalize (a : Fin m → ℂˣ) (x : Pairs m) :
    ordinary a ((φ (n 1)).val x) = (φ (n (character o a))).val (ordinary a x) := by
  simp only [n, map_mul, Subgroup.coe_mul, LinearEquiv.mul_apply]
  rw [upper h, lower h, upper h]
  simp

theorem reflection (a : Fin m → ℂˣ) (x : Pairs m) :
    (φ (n 1)).val (ordinary a x) = ordinary (reflect o a) ((φ (n 1)).val x) := by
  have he := normalize h a x
  rw [n_diag (character o a), map_mul, Subgroup.coe_mul, LinearEquiv.mul_apply, h.diag] at he
  let b := fun i => character o a ^ coroot o i
  apply (scale (includeOrdinary b)).injective
  change ordinary b _ = ordinary b (ordinary (a / b) _)
  rw [← ordinary_mul, mul_div_cancel, he]
  rfl

end Lift

def axial (r : PairSigns m) (i : Fin m) : Roots r := ⟨.inr i,rfl⟩

def invert (S : Finset (Fin m)) (a : Fin m → ℂˣ) := fun i => if i ∈ S then (a i)⁻¹ else a i

theorem reflect_axial (r : PairSigns m) (i : Fin m) (a : Fin m → ℂˣ) :
    reflect (axial r i) a = invert {i} a := by
  have ht : character (axial r i) a = a i := by
    simp [character, axial, vector, lowerVector, evaluate_axis, includeOrdinary]
  funext j
  rw [reflect, ht]
  by_cases h : j = i
  · subst j
    simp [invert, coroot, axial, vector, lowerVector, axis, sq]
  · simp [invert, coroot, axial, vector, lowerVector, axis, h]

theorem invert_lift (hc : RealEllipticCorootStatement) (r : PairSigns m) (S : Finset (Fin m)) :
    ∃ f ∈ neutral r, ∀ a x, f (ordinary a x) = ordinary (invert S a) (f x) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨id, neutral_id r, fun a x => by unfold invert; simp⟩
  | @insert i S hi ih =>
    obtain ⟨φ,h⟩ := hc m r (axial r i)
    obtain ⟨f,hf,hfa⟩ := ih
    refine ⟨_, neutral_mul (h.mem_neutral (n 1)) hf, fun a x => ?_⟩
    have hs : invert {i} (invert S a) = invert (insert i S) a := by
      funext j
      by_cases hj : j = i <;> simp [invert,hj,hi]
    simp only [Function.comp_apply, hfa, Lift.reflection h, reflect_axial, hs]

open Weil.Archimedean RealWeil

/-- A lift in the neutral centralizer simultaneously removes the action of a
Weil element on the ordinary part of every elliptic torus section. -/
theorem correction (hc : RealEllipticCorootStatement) (r : PairSigns m) (γ : RealWeil) :
    ∃ f ∈ neutral r, ∀ (b : EvenOrthogonal.Half m → ℕ) (a : Fin m → ℂˣ) (x : Pairs m),
      f (scale (ellipticSection b γ * SemidirectProduct.inl (includeOrdinary a) *
        (ellipticSection b γ)⁻¹).left x) = ordinary a (f x) := by
  cases hg : γ.parity with
  | false =>
    refine ⟨id, neutral_id r, fun b a x => ?_⟩
    rw [section_conj, ellipticAction_apply]
    simp [hg, ordinary]
  | true =>
    obtain ⟨f,hf,ha⟩ := invert_lift hc r Finset.univ
    refine ⟨f,hf, fun b a x => ?_⟩
    have hi : (includeOrdinary a)⁻¹ = includeOrdinary a⁻¹ := by
      funext i
      cases i <;> simp [includeOrdinary]
    rw [section_conj, ellipticAction_apply, ite_eq_left hg, hi]
    change f (ordinary a⁻¹ x) = _
    rw [ha]
    unfold invert
    simp

def difference (r : PairSigns m) {i j : Fin m} (h : i < j)
    (hr : r (some i) = r (some j)) : Roots r := ⟨.inl (.inl ⟨(i,j),h⟩), hr⟩

theorem reflect_difference (r : PairSigns m) {i j : Fin m} (h : i < j)
    (hr : r (some i) = r (some j)) (a : Fin m → ℂˣ) :
    reflect (difference r h hr) a = a ∘ Equiv.swap i j := by
  have hc : character (difference r h hr) a = a i / a j := by
    simp [character, difference, vector, lowerVector, evaluate_sub,
      evaluate_axis, includeOrdinary]
  funext k
  rw [reflect, hc]
  by_cases hi : k = i
  · subst k
    simp [coroot, difference, vector, lowerVector, axis, h.ne]
  by_cases hj : k = j
  · subst k
    simp [coroot, difference, vector, lowerVector, axis, h.ne']
  simp [coroot, difference, vector, lowerVector, axis, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]

theorem swap_lift (hc : RealEllipticCorootStatement) (r : PairSigns m) (i j : Fin m)
    (hr : r (some i) = r (some j)) :
    ∃ f ∈ neutral r, ∀ a x, f (ordinary a x) = ordinary (a ∘ Equiv.swap i j) (f x) := by
  rcases lt_trichotomy i j with h|rfl|h
  · obtain ⟨φ,hφ⟩ := hc m r (difference r h hr)
    exact ⟨_,hφ.mem_neutral (n 1),fun a x => by rw [Lift.reflection hφ, reflect_difference]⟩
  · exact ⟨id, neutral_id r, fun a x => by simp⟩
  · obtain ⟨φ,hφ⟩ := hc m r (difference r h hr.symm)
    exact ⟨_,hφ.mem_neutral (n 1),fun a x => by rw [Lift.reflection hφ, reflect_difference,
      Equiv.swap_comm j i]⟩

/-- Pullback of the ordinary coordinates, independently of the last pair. -/
def pull (w : SignedOrder m) (a : Fin m → ℂˣ) (i : Fin m) :=
  SignedOrder.oriented (a (w.1 i)) (w.2 i)

def Induces (g : Pairs m → Pairs m) (w : SignedOrder m) : Prop :=
  ∀ a x, g (ordinary (pull w a) x) = ordinary a (g x)

def Normalizes (g : Pairs m → Pairs m) : Prop :=
  ∀ a, ∃ b, ∀ x, g (ordinary a x) = ordinary b (g x)

theorem Induces.normalizes {g : Pairs m → Pairs m} {w : SignedOrder m}
    (h : Induces g w) : Normalizes g := by
  intro a
  let b := fun i => SignedOrder.oriented (a (w.1.symm i)) (w.2 (w.1.symm i))
  have he : pull w b = a := by
    funext i
    simp only [pull, b, Equiv.symm_apply_apply]
    cases w.2 i <;> simp [SignedOrder.oriented]
  exact ⟨b,fun x => by simpa only [he] using h b x⟩

end EllipticOddWeyl

open EllipticOddWeyl EllipticSum

/-- The normalizer of the ordinary torus acts by precisely the signed permutations
preserving the sign blocks. The realization direction uses the rank one maps. -/
def RealEllipticOddWeylStatement : Prop :=
  ∀ (m : ℕ) (r : PairSigns m),
    (∀ g ∈ neutral r, Normalizes g → ∃! w : Stabilizer r, Induces g w.val) ∧
    (RealEllipticCorootStatement → ∀ w : Stabilizer r, ∃ g ∈ neutral r, Induces g w.val)

end Langlands.Endoscopy.Real
