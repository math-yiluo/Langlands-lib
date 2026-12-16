import Langlands.Endoscopy.Real.RealEllipticLatticeStatement

/-! # Torus eigenvectors in the skew centralizer of a twisted sign -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticPlanes EllipticInvolution EllipticComponent
  EllipticLattice EllipticConnected EllipticDiscriminant

namespace EllipticOddRoots

variable {m : ℕ} {r : PairSigns m}

theorem cross_comm (x y : Pairs m) : cross x y = cross y x := by
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem cross_add (x y z : Pairs m) : cross x (y + z) = cross x y + cross x z := by
  simp [cross, mul_add, add_add_add_comm, Finset.sum_add_distrib]

theorem cross_smul (c : ℂ) (x y : Pairs m) : cross x (c • y) = c * cross x y := by
  simp [cross, Finset.mul_sum, mul_add, mul_left_comm]

def pairing (x : Pairs m) : Pairs m →ₗ[ℂ] ℂ where
  toFun := cross x
  map_add' := cross_add x
  map_smul' c := cross_smul c x

/-- The Lie algebra cut out by the form and the twisted sign. -/
def skewCentralizer (r : PairSigns m) : Submodule ℂ (Module.End ℂ (Pairs m)) where
  carrier := {X | (∀ x y, cross x (X y) + cross y (X x) = 0) ∧
    ∀ x, EllipticInvolution.twist r (X x) = X (EllipticInvolution.twist r x)}
  zero_mem' := by simp [cross]
  add_mem' := by
    intro X Y h k
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · simp only [LinearMap.add_apply, cross_add]
      rw [add_add_add_comm, h.1, k.1, add_zero]
    · simp only [LinearMap.add_apply, map_add, h.2, k.2]
  smul_mem' := by
    intro c X h
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · simp only [LinearMap.smul_apply, cross_smul, ← mul_add]
      rw [h.1, mul_zero]
    · simp only [LinearMap.smul_apply, map_smul, h.2]

/-- The image of `u ∧ v` in the orthogonal Lie algebra. -/
def wedgeOp (u v : Pairs m) : Module.End ℂ (Pairs m) :=
  (pairing v).smulRight u - (pairing u).smulRight v

theorem wedge_apply (u v x : Pairs m) :
    wedgeOp u v x = cross v x • u - cross u x • v := rfl

theorem wedge_skew (u v x y : Pairs m) :
    cross x (wedgeOp u v y) + cross y (wedgeOp u v x) = 0 := by
  change pairing x (wedgeOp u v y) + pairing y (wedgeOp u v x) = 0
  simp only [wedge_apply, map_sub, map_smul, smul_eq_mul]
  simp only [pairing, LinearMap.coe_mk, AddHom.coe_mk]
  rw [cross_comm x u, cross_comm x v, cross_comm y u, cross_comm y v]
  ring

theorem wedge_map (g : Pairs m ≃ₗ[ℂ] Pairs m)
    (h : ∀ x y, cross (g x) (g y) = cross x y) (u v x : Pairs m) :
    g (wedgeOp u v x) = wedgeOp (g u) (g v) (g x) := by
  simp only [wedge_apply, map_sub, map_smul, h]

theorem wedge_weight (g : Pairs m ≃ₗ[ℂ] Pairs m)
    (h : ∀ x y, cross (g x) (g y) = cross x y) {u v : Pairs m} {c d : ℂ}
    (hu : g u = c • u) (hv : g v = d • v) (x : Pairs m) :
    g (wedgeOp u v x) = (c * d) • wedgeOp u v (g x) := by
  rw [wedge_map g h, hu, hv, wedge_apply, wedge_apply, cross_comm _ (g x),
    cross_smul, cross_comm _ (g x), cross_smul, cross_comm (g x) v, cross_comm (g x) u,
    smul_sub]
  simp only [smul_smul]
  congr 2 <;> ring

/-- A label in the second summand uses the final line of the same sign as `i`.
These labels may name the same line. -/
abbrev Line (m : ℕ) := (Fin m × Bool) ⊕ Fin m

def index : Line m → Fin m
  | .inl (i, _) | .inr i => i

def line (r : PairSigns m) : Line m → Pairs m
  | .inl (i, true) => Pi.single (some i) (1, 0)
  | .inl (i, false) => Pi.single (some i) (0, 1)
  | .inr i => Pi.single none (1, sign r none * sign r (some i))

def lineWeight : Line m → Lattice m
  | .inl (i, true) => axis i
  | .inl (i, false) => -axis i
  | .inr _ => 0

theorem twist_line (r : PairSigns m) (l : Line m) :
    EllipticInvolution.twist r (line r l) = sign r (some (index l)) • line r l := by
  funext j
  rw [twist_apply, Pi.smul_apply]
  rcases l with ⟨i, _|_⟩|i <;> cases j <;> simp [lastSwap, line, index, Pi.single_apply] <;>
    try split <;> simp_all
  all_goals simp [mul_left_comm (sign r (some i)), ← mul_assoc, sign_sq]

theorem scale_line (r : PairSigns m) (a : Fin m → ℂˣ) (l : Line m) :
    scale (includeOrdinary a) (line r l) =
      (evaluate (includeOrdinary a) (lineWeight l)).val • line r l := by
  funext j
  have h0 : evaluate (includeOrdinary a) 0 = 1 := by simp [evaluate]
  rcases l with ⟨i, _|_⟩|i <;> cases j <;>
    simp [scale, pairScale, line, lineWeight, evaluate_neg, evaluate_axis, h0,
      includeOrdinary, Pi.single_apply] <;> split <;> simp_all

abbrev Slot (r : PairSigns m) := Fin m ⊕ Signed r

theorem count (r : PairSigns m) :
    Fintype.card (Slot r) =
      EllipticSum.positive r * (2 * EllipticSum.positive r + 1) + negative r * (2 * negative r + 1) := by
  simp only [Slot, Signed, Fintype.card_sum, Fintype.card_fin, card_roots]
  have hr := EllipticConnected.rank r
  nlinarith

def legs : Slot r → Line m × Line m
  | .inl i => (.inl (i, true), .inl (i, false))
  | .inr (.inl ⟨.inl (.inl p), _⟩) => (.inl (p.val.2, true), .inl (p.val.1, false))
  | .inr (.inl ⟨.inl (.inr p), _⟩) => (.inl (p.val.1, false), .inl (p.val.2, false))
  | .inr (.inl ⟨.inr i, _⟩) => (.inl (i, false), .inr i)
  | .inr (.inr ⟨.inl (.inl p), _⟩) => (.inl (p.val.2, false), .inl (p.val.1, true))
  | .inr (.inr ⟨.inl (.inr p), _⟩) => (.inl (p.val.1, true), .inl (p.val.2, true))
  | .inr (.inr ⟨.inr i, _⟩) => (.inl (i, true), .inr i)

def weight : Slot r → Lattice m := Sum.elim (fun _ => 0) (vector 1)

theorem same_sign (j : Slot r) :
    sign r (some (index (legs j).1)) = sign r (some (index (legs j).2)) := by
  have aux (i k : Fin m) (h : r (some i) = r (some k)) :
      sign r (some i) = sign r (some k) := by
    change ((↑(r (some i)) : ℤ) : ℂ) = ((↑(r (some k)) : ℤ) : ℂ)
    rw [h]
  rcases j with i | (⟨(p|p)|i,h⟩ | ⟨(p|p)|i,h⟩) <;> first | rfl | exact aux _ _ h.symm

theorem weight_eq (j : Slot r) :
    weight j = lineWeight (legs j).1 + lineWeight (legs j).2 := by
  rcases j with i | (⟨(p|p)|i,h⟩ | ⟨(p|p)|i,h⟩) <;>
    simp [weight, legs, lineWeight, vector, lowerVector, sub_eq_add_neg, add_comm]

def operator (j : Slot r) : Module.End ℂ (Pairs m) :=
  wedgeOp (line r (legs j).1) (line r (legs j).2)

def generator (j : Slot r) : skewCentralizer r := by
  refine ⟨operator j, wedge_skew _ _, fun x => ?_⟩
  unfold operator
  rw [wedge_weight _ (twist_isometry r) (twist_line r _) (twist_line r _),
    same_sign j, sign_sq, one_smul]

theorem eigenvector (j : Slot r) (a : Fin m → ℂˣ) (x : Pairs m) :
    ordinary a ((generator j).val x) =
      (evaluate (includeOrdinary a) (weight j)).val • (generator j).val (ordinary a x) := by
  change scale _ (operator j x) = _ • operator j (scale _ x)
  unfold operator
  rw [wedge_weight _ (cross_scale _) (scale_line r a _) (scale_line r a _),
    weight_eq, evaluate_add, Units.val_mul]

theorem cross_single (i : Half m) (v : ℂ × ℂ) (x : Pairs m) :
    cross (Pi.single i v) x = v.1 * (x i).2 + v.2 * (x i).1 := by
  unfold cross
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

theorem toral (r : PairSigns m) (i : Fin m) (x : Pairs m) :
    (generator (r := r) (.inl i)).val x =
      Pi.single (some i) ((x (some i)).1, -(x (some i)).2) := by
  change operator (r := r) (.inl i) x = _
  simp only [operator, legs, line, wedge_apply, cross_single]
  funext j
  by_cases h : j = some i <;> simp [h]

end EllipticOddRoots

open EllipticOddRoots

/-- Completeness of the explicit toral and root vectors in the skew centralizer. -/
def RealEllipticOddRootsStatement : Prop :=
  ∀ (m : ℕ) (r : PairSigns m), ∃ b : Module.Basis (Slot r) ℂ (skewCentralizer r),
    ∀ j, b j = generator j

end Langlands.Endoscopy.Real
