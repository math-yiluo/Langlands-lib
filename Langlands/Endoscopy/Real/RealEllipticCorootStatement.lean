import Langlands.Endoscopy.Real.RealEllipticOddRootsStatement
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! # Normalizing rank one operators in the twisted sign centralizer -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EllipticPlanes EllipticInvolution EllipticComponent EllipticLattice
  EllipticConnected EllipticDiscriminant EllipticOddRoots

namespace EllipticCoroot

attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : ℕ} {r : PairSigns m}

abbrev End (m : ℕ) := Module.End ℂ (Pairs m)

theorem negative_smul (c : ℂ) (X : End m) : (-c) • X = -(c • X) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.smul_apply, LinearMap.neg_apply, neg_smul]

theorem minus_one (X : End m) : (-1 : ℂ) • X = -X := by
  rw [negative_smul, one_smul]

theorem bracket_smul (X Y : End m) (c : ℂ) : ⁅X, c • Y⁆ = c • ⁅X, Y⁆ := by
  apply LinearMap.ext
  intro x
  change X (c • Y x) - c • Y (X x) = c • (X (Y x) - Y (X x))
  rw [map_smul, smul_sub]

theorem wedge_swap (u v : Pairs m) : wedgeOp v u = -wedgeOp u v := by
  simp only [wedgeOp, neg_sub]

theorem wedge_scalar (c : ℂ) (u v : Pairs m) : wedgeOp (c • u) v = c • wedgeOp u v := by
  apply LinearMap.ext
  intro x
  simp only [wedge_apply, LinearMap.smul_apply, smul_sub, smul_smul]
  rw [cross_comm _ x, cross_comm (c • u) x, cross_smul, cross_comm x u, mul_comm c (cross x v)]

theorem wedge_scalar' (c : ℂ) (u v : Pairs m) : wedgeOp u (c • v) = c • wedgeOp u v := by
  rw [wedge_swap, wedge_scalar, wedge_swap v u, smul_neg]

theorem bracket_wedge (X : End m) (h : ∀ x y, cross x (X y) + cross y (X x) = 0)
    (u v : Pairs m) : ⁅X, wedgeOp u v⁆ = wedgeOp (X u) v + wedgeOp u (X v) := by
  apply LinearMap.ext
  intro x
  have hx (z : Pairs m) : cross (X z) x = -cross z (X x) := by
    rw [cross_comm, ← add_eq_zero_iff_eq_neg]
    exact h x z
  change X (wedgeOp u v x) - wedgeOp u v (X x) = wedgeOp (X u) v x + wedgeOp u (X v) x
  simp only [wedge_apply, map_sub, map_smul, hx, neg_smul]
  abel

theorem bracket_opposite (u v U V : Pairs m) (d : ℂ) (hu : cross u U = 1)
    (hm : cross v U = 0) (hn : cross u V = 0) (hv : cross v V = d) :
    ⁅wedgeOp u v, wedgeOp U V⁆ = -wedgeOp v V - d • wedgeOp u U := by
  rw [bracket_wedge _ (wedge_skew u v), wedge_apply, wedge_apply, hu, hm, hn, hv,
    zero_smul, one_smul, zero_sub, zero_smul, sub_zero, ← neg_one_smul ℂ v, wedge_scalar,
    minus_one, wedge_scalar', wedge_swap U u, smul_neg, sub_eq_add_neg, neg_neg]

/-- Infinitesimal action of a coordinate cocharacter. -/
def H (w : Lattice m) : End m := ∑ i, (w i : ℂ) •
  wedgeOp (Pi.single (some i) (1,0)) (Pi.single (some i) (0,1))

theorem H_add (w z : Lattice m) : H (w + z) = H w + H z := by
  simp [H, add_smul, Finset.sum_add_distrib]

theorem H_neg (w : Lattice m) : H (-w) = -H w := by
  simp only [H, Pi.neg_apply, Int.cast_neg, negative_smul, Finset.sum_neg_distrib]

theorem H_axis (i : Fin m) : H (axis i) =
    wedgeOp (Pi.single (some i) (1,0)) (Pi.single (some i) (0,1)) := by
  simp [H, axis, Pi.single_apply, ite_smul]

theorem H_mem (r : PairSigns m) (w : Lattice m) : H w ∈ skewCentralizer r := by
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact (generator (r := r) (.inl i)).property

theorem H_plane (w : Lattice m) (i : Fin m) (v : ℂ × ℂ) :
    H w (Pi.single (some i) v) = (w i : ℂ) • Pi.single (some i) (v.1, -v.2) := by
  rw [H, LinearMap.sum_apply, Finset.sum_eq_single i]
  · rw [LinearMap.smul_apply, wedge_apply, cross_single, cross_single]
    simp only [Pi.single_eq_same, one_mul, zero_mul, zero_add, add_zero]
    congr 1
    funext j
    by_cases h : j = some i <;> simp [h]
  · intro j _ hj
    rw [LinearMap.smul_apply, wedge_apply, cross_single, cross_single]
    simp [hj]
  · simp

theorem H_final (w : Lattice m) (v : ℂ × ℂ) : H w (Pi.single none v) = 0 := by
  simp [H, LinearMap.sum_apply, wedge_apply, cross_single]

def dot (w z : Lattice m) : ℂ := ∑ i, (w i : ℂ) * (z i : ℂ)

theorem dot_neg (w z : Lattice m) : dot w (-z) = - dot w z := by
  simp [dot, Finset.sum_neg_distrib]

theorem dot_add (w z t : Lattice m) : dot w (z + t) = dot w z + dot w t := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem dot_axis (w : Lattice m) (i : Fin m) : dot w (axis i) = w i := by
  simp [dot, axis, Pi.single_apply]

theorem H_line (r : PairSigns m) (w : Lattice m) (l : Line m) :
    H w (line r l) = dot w (lineWeight l) • line r l := by
  rcases l with ⟨i, _|_⟩|i
  · simp only [line, lineWeight, H_plane, dot_neg, dot_axis, neg_smul, ← smul_neg]
    congr 1
    funext j
    by_cases h : j = some i <;> simp [h]
  · simp [line, lineWeight, H_plane, dot_axis]
  · simp [line, lineWeight, H_final, dot]

theorem H_bracket (w : Lattice m) (j : Slot r) :
    ⁅H w, operator j⁆ = dot w (weight j) • operator j := by
  unfold operator
  rw [bracket_wedge _ (H_mem r w).1, H_line, H_line, wedge_scalar, wedge_scalar',
    weight_eq, dot_add, add_smul]

/-- Use the positive root for the upper unipotent. -/
def E (o : Roots r) : End m := operator (r := r) (.inr (.inr o))

def normalizer (r : PairSigns m) : Orbits m → ℂ
  | .inl _ => -1
  | .inr i => -(sign r none * sign r (some i))

def F (o : Roots r) : End m := normalizer r o.val • operator (r := r) (.inr (.inl o))

def coroot (o : Roots r) : Lattice m := vector 2 (r := r) (.inr o)

theorem dot_lower (o : Roots r) : dot (coroot o) (lowerVector 1 o.val) = -2 := by
  rcases o with ⟨(⟨⟨i,j⟩,h⟩|⟨⟨i,j⟩,h⟩)|i, _⟩
  · change i < j at h
    simp only [coroot, vector, lowerVector, sub_eq_add_neg, dot_add, dot_neg, dot_axis]
    norm_num [axis, Pi.single_apply, h.ne, h.ne']
  · change i < j at h
    simp only [coroot, vector, lowerVector, dot_add, dot_neg, dot_axis]
    norm_num [axis, Pi.single_apply, h.ne, h.ne']
  · simp only [coroot, vector, lowerVector, one_smul, dot_neg, dot_axis, neg_neg]
    simp [axis]

theorem H_nonzero (o : Roots r) : H (coroot o) ≠ 0 := by
  intro h
  have hz (i : Fin m) : ((coroot o i) : ℂ) = 0 := by
    have hi := H_plane (coroot o) i (1,0)
    rw [h] at hi
    simpa using (congrArg Prod.fst (congrFun hi (some i))).symm
  have hn := dot_lower o
  simp [dot, hz] at hn

theorem bracket_E_F (o : Roots r) : ⁅E o, F o⁆ = H (coroot o) := by
  unfold E F
  rw [bracket_smul]
  rcases o with ⟨(⟨⟨i,j⟩,h⟩|⟨⟨i,j⟩,h⟩)|i, _⟩
  · change i < j at h
    simp only [normalizer, operator, legs, line, coroot, vector, lowerVector,
      sub_eq_add_neg, H_neg, H_add, H_axis, minus_one]
    rw [bracket_opposite _ _ _ _ 1 (by simp [cross_single]) (by simp [cross_single, h.ne])
      (by simp [cross_single, h.ne']) (by simp [cross_single]), one_smul,
      wedge_swap (Pi.single (some j) (0,1)) (Pi.single (some j) (1,0))]
    abel
  · change i < j at h
    simp only [normalizer, operator, legs, line, coroot, vector, lowerVector,
      neg_neg, H_add, H_axis, minus_one]
    rw [bracket_opposite _ _ _ _ 1 (by simp [cross_single]) (by simp [cross_single, h.ne'])
      (by simp [cross_single, h.ne]) (by simp [cross_single]), one_smul]
    abel
  · let s := sign r none * sign r (some i)
    have hs : s * (2 * s) = 2 := by
      calc
        _ = 2 * (sign r none * sign r none) * (sign r (some i) * sign r (some i)) := by
          unfold s
          ring
        _ = 2 := by rw [sign_sq, sign_sq, mul_one, mul_one]
    have hz (z : Pairs m) : wedgeOp z z = 0 := sub_self _
    simp only [normalizer, operator, legs, line, coroot, vector, lowerVector,
      neg_neg, two_smul ℤ, H_add, H_axis]
    rw [bracket_opposite _ _ _ _ (2 * s) (by simp [cross_single]) (by simp [cross_single])
      (by simp [cross_single]) (by simp [cross_single, s, two_mul]), hz, neg_zero,
      zero_sub, negative_smul, smul_neg, neg_neg, smul_smul, hs, two_smul ℂ]

theorem triple (o : Roots r) : IsSl2Triple (H (coroot o)) (E o) (F o) where
  h_ne_zero := H_nonzero o
  lie_e_f := bracket_E_F o
  lie_h_e_nsmul := by
    unfold E
    rw [H_bracket]
    simp only [EllipticOddRoots.weight, Sum.elim_inr, vector, dot_neg, dot_lower, neg_neg, two_smul ℂ, two_smul ℕ]
  lie_h_f_nsmul := by
    unfold F
    rw [bracket_smul, H_bracket]
    simp only [EllipticOddRoots.weight, Sum.elim_inr, vector, dot_lower, negative_smul, two_smul ℂ, two_smul ℕ,
      smul_neg, smul_add]

open Matrix.SpecialLinearGroup

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℂ

/-- The exponential polynomial for a root operator of cube zero. -/
def unipotent (X : End m) (t : ℂ) (x : Pairs m) :=
  x + t • X x + (t ^ 2 / 2) • X (X x)

def cocharacter (w : Lattice m) (a : ℂˣ) := ordinary (fun i => a ^ w i)

structure RankOne (o : Roots r) (φ : SL →* centralizer r) : Prop where
  upper (t : ℂ) (x : Pairs m) : (φ (transvection zero_ne_one t)).val x = unipotent (E o) t x
  lower (t : ℂ) (x : Pairs m) : (φ (transvection one_ne_zero t)).val x = unipotent (F o) t x
  diag (a : ℂˣ) (x : Pairs m) : (φ (diag2 a.val a.ne_zero)).val x = cocharacter (coroot o) a x

namespace RankOne

variable {o : Roots r} {φ ψ : SL →* centralizer r}

theorem unique (h : RankOne o φ) (k : RankOne o ψ) : φ = ψ := by
  apply MonoidHom.ext
  intro g
  refine Matrix.SL2.transvection_induction (fun g => φ g = ψ g) ?_ ?_ g
  · intro i j hij t
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact (h.upper t x).trans (k.upper t x).symm
    · exact (h.lower t x).trans (k.lower t x).symm
    · exact (hij rfl).elim
  · intro a b ha hb
    rw [map_mul, map_mul, ha, hb]

theorem curves (h : RankOne o φ) (g : SL) :
    ∃ f : ℂ → centralizer r, f 0 = 1 ∧ f 1 = φ g ∧
      ∀ x : ℂ → Pairs m, Continuous x → Continuous (fun t => (f t).val (x t)) := by
  have cont (X : End m) (c : ℂ) (x : ℂ → Pairs m) (hx : Continuous x) :
      Continuous (fun t => unipotent X (t * c) (x t)) := by
    have hX := X.continuous_of_finiteDimensional
    exact (hx.add ((continuous_id.mul continuous_const).smul (hX.comp hx))).add
      ((((continuous_id.mul continuous_const).pow 2).div_const 2).smul (hX.comp (hX.comp hx)))
  induction g using Matrix.SL2.transvection_induction with
  | htransvec i j hij c =>
    refine ⟨fun t => φ (transvection hij (t * c)), ?_, by simp, ?_⟩
    · simp
    · intro x hx
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simp only [h.upper]
        exact cont _ _ _ hx
      · simp only [h.lower]
        exact cont _ _ _ hx
      · exact (hij rfl).elim
  | hmul a b ha hb =>
    obtain ⟨u,u0,u1,hu⟩ := ha
    obtain ⟨v,v0,v1,hv⟩ := hb
    exact ⟨fun t => u t * v t, by simp [u0,v0], by simp [u1,v1],
      fun x hx => hu _ (hv x hx)⟩

theorem mem_neutral (h : RankOne o φ) (g : SL) :
    (fun x => (φ g).val x) ∈ neutral r := by
  obtain ⟨f,h0,h1,hf⟩ := h.curves g
  have hc : Continuous (fun t x => (f t).val x) := continuous_pi fun x => hf _ continuous_const
  refine (isPreconnected_range hc).subset_connectedComponentIn ⟨0, ?_⟩ ?_ ⟨1, ?_⟩
  · exact congrArg (fun a : centralizer r => fun x => a.val x) h0
  · rintro _ ⟨t,rfl⟩
    exact ⟨f t,rfl⟩
  · exact congrArg (fun a : centralizer r => fun x => a.val x) h1

end RankOne

end EllipticCoroot

open EllipticCoroot

/-- Integrate the normalized triple for each positive root in the sign centralizer. -/
def RealEllipticCorootStatement : Prop :=
  ∀ (m : ℕ) (r : PairSigns m) (o : Roots r), ∃ φ : SL →* centralizer r, RankOne o φ

end Langlands.Endoscopy.Real
