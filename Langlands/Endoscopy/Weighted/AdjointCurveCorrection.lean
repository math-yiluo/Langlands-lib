import Langlands.Endoscopy.Weighted.AdjointCurvePolynomial
import Langlands.Endoscopy.Weighted.ContractedAdNilpotence
import Langlands.Endoscopy.Weighted.AssociatedExponential

/-! # Correcting the logarithmic derivative of a polynomial adjoint action -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Polynomial
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted.AdjointCurve

open ContractedAdNilpotence GradedNilpotent

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

local notation "V" => Additive (lieKernel G k)
local notation "E" => Module.End k V
local notation "F" => principalFiltration p
local notation "M" => (Ngo.coxeterBound p.base - 1 : ℕ)

/-- The coefficient of index `i` raises the principal filtration by at least `i`. -/
def Raises (A : E[X]) : Prop :=
  ∀ (i : ℕ) (m : ℤ) (v : V), v ∈ F m → A.coeff i v ∈ F (m+i)

theorem filtration_le {i j : ℤ} (h : i ≤ j) : F j ≤ F i :=
  iSup_le fun n => principalGrade_le_principalFiltration p (h.trans n.2)

theorem high_eq_zero {j : ℤ} (hj : (M : ℤ) < j) {v : V} (hv : v ∈ F j) : v = 0 := by
  have h := filtration_le p (show (M : ℤ) + 1 ≤ j by omega) hv
  rwa [principalFiltration_eq_bot, Submodule.mem_bot] at h

variable {p}

theorem Raises.degree {A : E[X]} (hA : Raises p A) : A.natDegree ≤ 2*M := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  refine LinearMap.ext fun v => high_eq_zero p (j := -(M : ℤ) + i) (by omega) ?_
  apply hA
  rw [principalFiltration_eq_top]
  trivial

theorem Raises.mul {A B : E[X]} (hA : Raises p A) (hB : Raises p B) : Raises p (A*B) := by
  intro i m v hv
  rw [coeff_mul, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro ij hij
  have he : ij.1 + ij.2 = i := by simpa using hij
  rw [Module.End.mul_apply, show m + i = m + ij.2 + (ij.1 : ℤ) by omega]
  exact hA _ _ _ (hB _ _ _ hv)

variable (p)

/-- An adjoint action together with a polynomial logarithmic derivative.
The coefficient at index `i` of the latter comes from height at least `i+1`. -/
structure Realized (A L : E[X]) : Prop where
  curve : ∃ f : k → Lie.AffinePoints G k, IsPolynomialCurve f ∧ f 0 = 1 ∧
    ∀ a, ev a A = adjoint G k (f a)
  raises : Raises p A
  diff : derivative A = L * A
  inner : ∀ i : ℕ, ∃ w ∈ F (i+1), L.coeff i = LieAlgebra.ad k V w

theorem realized_one : Realized p 1 0 where
  curve := ⟨fun _ => 1, ⟨1, fun a => map_one _⟩, rfl, fun a => by rw [map_one, map_one]⟩
  raises := by
    intro i m v hv
    cases i with
    | zero => rw [coeff_one_zero, Module.End.one_apply, Nat.cast_zero, add_zero]; exact hv
    | succ i => rw [coeff_one, ite_eq_right (Nat.succ_ne_zero _), LinearMap.zero_apply]; exact zero_mem _
  diff := by simp
  inner := fun i => ⟨0, zero_mem _, by simp⟩

variable {p} {A L : Polynomial (Module.End k (Additive (lieKernel G k)))}

theorem Realized.initial (h : Realized p A L) : A.coeff 0 = 1 := by
  obtain ⟨f, _, hf, e⟩ := h.curve
  rw [← ev_zero (k := k), e, hf, map_one]

/-- Push a constant tangent along the adjoint action and take its inner derivation. -/
def innerAt (w : V) : E →ₗ[k] E where
  toFun b := LieAlgebra.ad k V (b w)
  map_add' b c := by rw [LinearMap.add_apply, map_add]
  map_smul' a b := by rw [LinearMap.smul_apply, map_smul]; rfl

theorem Realized.conjugate [Infinite k] (h : Realized p A L) (w : V) :
    A * C (LieAlgebra.ad k V w) = transform (innerAt w) A * A := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  obtain ⟨f, _, _, he⟩ := h.curve
  apply ev_ext (k := k)
  intro a
  rw [map_mul, ev_C, map_mul, ev_transform, he]
  exact LinearMap.ext fun v => Lie.adjoint_lie k (f a) w v

/-- Appending a curve of logarithmic derivative `T^n ad(w)` changes only
coefficients starting at `n`, with increment `ad(w)` there. -/
theorem Realized.append [Infinite k] (h : Realized p A L) (n : ℕ) (w : V)
    (hw : w ∈ F (n+1)) {B : E[X]} (hB : Raises p B)
    (hd : derivative B = monomial n (LieAlgebra.ad k V w) * B)
    (g : k → Lie.AffinePoints G k) (hg : IsPolynomialCurve g) (hg0 : g 0 = 1)
    (eg : ∀ a, ev a B = adjoint G k (g a)) :
    ∃ A' L', Realized p A' L' ∧ (∀ i < n, L'.coeff i = L.coeff i) ∧
      L'.coeff n = L.coeff n + LieAlgebra.ad k V w := by
  let P := transform (innerAt w) A
  have hc (i : ℕ) : P.coeff i = LieAlgebra.ad k V (A.coeff i w) :=
    coeff_transform _ _ _
  refine ⟨A*B, L + P*X^n, ⟨?_, h.raises.mul hB, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨f, ⟨q, hq⟩, hf, ef⟩ := h.curve
    obtain ⟨r, hr⟩ := hg
    refine ⟨fun a => f a * g a, ⟨q*r, ?_⟩, by simp only [hf, hg0, mul_one], ?_⟩
    · intro a
      rw [map_mul, hq, hr]
    · intro a
      rw [map_mul, ef, eg, map_mul]
  · rw [derivative_mul, h.diff, hd, add_mul, mul_assoc L,
      ← C_mul_X_pow_eq_monomial, ← mul_assoc A _ B, ← mul_assoc A _ (X^n), h.conjugate w,
      mul_assoc (transform _ A) A, ← (commute_X_pow A n).eq]
    simp only [P, mul_assoc]
  · intro i
    obtain ⟨y, hy, ey⟩ := h.inner i
    rw [coeff_add, ey, coeff_mul_X_pow']
    split
    · rename_i hni
      refine ⟨y + A.coeff (i-n) w, add_mem hy ?_, by rw [hc, map_add]⟩
      rw [show (i : ℤ)+1 = (n : ℤ)+1 + ((i-n : ℕ) : ℤ) by omega]
      exact h.raises _ _ _ hw
    · exact ⟨y, hy, add_zero _⟩
  · intro i hi
    rw [coeff_add, coeff_mul_X_pow', ite_eq_right (not_le.mpr hi), add_zero]
  · rw [coeff_add, coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self, hc, h.initial,
      Module.End.one_apply]

end Langlands.Endoscopy.Weighted.AdjointCurve
