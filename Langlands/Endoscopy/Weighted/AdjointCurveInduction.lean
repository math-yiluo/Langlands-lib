import Langlands.Endoscopy.Weighted.AdjointCurveRoot

/-! # Successive construction of the exponential adjoint action -/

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

/-- The given increment can be made at index `n` of the logarithmic derivative
without changing earlier coefficients. -/
private def CanAdd (n : ℕ) (w : V) : Prop :=
  ∀ (A L : E[X]), Realized p A L →
    ∃ A' L', Realized p A' L' ∧ (∀ i < n, L'.coeff i = L.coeff i) ∧
      L'.coeff n = L.coeff n + LieAlgebra.ad k V w

private theorem canAdd_zero (n : ℕ) : CanAdd p n 0 := by
  intro A L h
  exact ⟨A, L, h, fun _ _ => rfl, by rw [map_zero, add_zero]⟩

private theorem canAdd_add (n : ℕ) (v w : V) (hv : CanAdd p n v) (hw : CanAdd p n w) :
    CanAdd p n (v+w) := by
  intro A L h
  obtain ⟨B, J, hB, hJ, ev⟩ := hv A L h
  obtain ⟨D, U, hD, hU, ew⟩ := hw B J hB
  exact ⟨D, U, hD, fun i hi => (hU i hi).trans (hJ i hi), by rw [ew, ev, map_add, add_assoc]⟩

variable [Infinite k]

private theorem canAdd (n : ℕ) (hn : n+1 < ringChar k) (w : V) (hw : w ∈ F (n+1)) :
    CanAdd p n w := by
  refine Submodule.iSup_induction _ (motive := CanAdd p n) hw ?_
    (canAdd_zero p n) (canAdd_add p n)
  intro r v hv
  have hr := r.2
  rw [Ngo.principalGrade, ite_eq_right (show r.val ≠ 0 by omega)] at hv
  refine Submodule.iSup_induction _ (motive := CanAdd p n) hv ?_
    (canAdd_zero p n) (canAdd_add p n)
  intro j y hy
  refine Submodule.iSup_induction _ (motive := CanAdd p n) hy ?_
    (canAdd_zero p n) (canAdd_add p n)
  intro hj z hz A L h
  have hj' : (n : ℤ)+1 ≤ p.base.height j := hj.symm ▸ hr
  have hm : z ∈ F (n+1) := principalGrade_le_principalFiltration p hj'
    (Ngo.rootWeightSpace_le_principalGrade p j hz)
  obtain ⟨B, g, hB, hd, hg, hg0, eg⟩ := root_curve p n j hj' (((n+1 : ℕ) : k)⁻¹ • z)
    (Submodule.smul_mem _ _ hz)
  rw [map_smul (LieAlgebra.ad k V), ← Nat.cast_smul_eq_nsmul k,
    smul_inv_smul₀ (index_ne_zero hn)] at hd
  exact h.append n z hm hB hd g hg hg0 eg

omit [Infinite k] in
private theorem target_inner (x : V) (hx : x ∈ F 1) (n : ℕ) :
    ∃ v ∈ F (n+1), (C (LieAlgebra.ad k V x)).coeff n = LieAlgebra.ad k V v := by
  rw [coeff_C]
  split
  · rename_i he
    subst n
    exact ⟨x, by simpa using hx, rfl⟩
  · exact ⟨0, zero_mem _, (map_zero _).symm⟩

private theorem match_through (x : V) (hx : x ∈ F 1) (r : ℕ) (hr : r < ringChar k) :
    ∃ A L, Realized p A L ∧ ∀ i < r, L.coeff i = (C (LieAlgebra.ad k V x)).coeff i := by
  induction r with
  | zero => exact ⟨1, 0, realized_one p, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    obtain ⟨A, L, h, he⟩ := ih (by omega)
    obtain ⟨y, hy, ey⟩ := h.inner n
    obtain ⟨z, hz, ez⟩ := target_inner p x hx n
    obtain ⟨B, J, hB, hJ, eJ⟩ := canAdd p n hr (z-y) (sub_mem hz hy) A L h
    refine ⟨B, J, hB, ?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact (hJ i hlt).trans (he i hlt)
    · rw [eJ, ey, ez, map_sub, add_comm, sub_add_cancel]

/-- Integrate a positive tangent by matching the logarithmic derivative up to
the last possible height. -/
theorem realize_constant (x : V) (hx : x ∈ F 1) (hp : M < ringChar k) :
    ∃ A, Realized p A (C (LieAlgebra.ad k V x)) := by
  obtain ⟨A, L, h, he⟩ := match_through p x hx M hp
  have hl : L = C (LieAlgebra.ad k V x) := by
    apply Polynomial.ext
    intro i
    by_cases hi : i < M
    · exact he i hi
    obtain ⟨y, hy, ey⟩ := h.inner i
    obtain ⟨z, hz, ez⟩ := target_inner p x hx i
    have hi' : (M : ℤ) < i+1 := by omega
    rw [ey, ez, high_eq_zero p hi' hy, high_eq_zero p hi' hz]
  rw [← hl]
  exact ⟨A, h⟩

/-- A polynomial lift of the adjoint exponential, with the addition law on its action. -/
theorem curve (x : V) (hx : x ∈ F 1) (hp : 2*M < ringChar k) :
    ∃ f : k → Lie.AffinePoints G k, IsPolynomialCurve f ∧ f 0 = 1 ∧
      (∀ a b, adjoint G k (f (a+b)) = adjoint G k (f a) * adjoint G k (f b)) ∧
      ∀ a : k, adjoint G k (f a) = ∑ i ∈ Finset.range (ringChar k),
        (a ^ i / (i.factorial : k)) • (LieAlgebra.ad k V x) ^ i := by
  obtain ⟨A, h⟩ := realize_constant p x hx (by omega)
  obtain ⟨f, hf, h0, he⟩ := h.curve
  have hd := h.raises.degree.trans_lt hp
  refine ⟨f, hf, h0, ?_, ?_⟩
  · intro a b
    rw [← he, ← he, ← he]
    exact ev_add_solution A _ h.diff hd h.initial a b
  · intro a
    rw [← he, ev_solution A _ h.diff hd, h.initial, mul_one]

end Langlands.Endoscopy.Weighted.AdjointCurve
