import Langlands.BaseChange.Unitary.SimilitudeElementaryFunctions
import Langlands.BaseChange.Unitary.LabesseLeviDescent
import Langlands.Representation.Jacquet.SplitIwahoriContraction

/-! # The boundedness criterion for standard Levis of similitude groups -/

noncomputable section

open Filter Topology

namespace Langlands.BaseChange.Unitary

section Compact

variable {R : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R] [T1Space R]

/-- An element whose products with all negative powers of a topologically nilpotent unit
stay in one compact set vanishes. -/
theorem eq_zero_of_inv_pow_mul_mem {a : Rˣ} (ha : Tendsto (fun k : ℕ => (a : R) ^ k) atTop (𝓝 0))
    {c : R} {Q : Set R} (hQ : IsCompact Q) (h : ∀ k : ℕ, ((a⁻¹ ^ k : Rˣ) : R) * c ∈ Q) :
    c = 0 := by
  by_contra hc
  have hU : ({c}ᶜ : Set R) ∈ 𝓝 (0 : R) := isOpen_compl_singleton.mem_nhds (Ne.symm hc)
  have hev : ∀ᶠ s in 𝓝 (0 : R), ∀ q ∈ Q, s * q ∈ ({c}ᶜ : Set R) := by
    refine hQ.eventually_forall_of_forall_eventually fun q _ => ?_
    have h0 := (continuous_mul (M := R)).tendsto ((0 : R), q)
    simp only [zero_mul] at h0
    exact h0 hU
  obtain ⟨k, hk⟩ := (ha.eventually hev).exists
  apply hk _ (h k)
  change (a : R) ^ k * (((a⁻¹ ^ k : Rˣ) : R) * c) = c
  rw [inv_pow, ← Units.val_pow_eq_pow_val, Units.mul_inv_cancel_left]

/-- A nonzero exponent forces vanishing when both families of translates are bounded. -/
theorem eq_zero_of_zpow_mul_mem {u : Rˣ} (hu : Tendsto (fun k : ℕ => (u : R) ^ k) atTop (𝓝 0))
    {d : ℤ} (hd : d ≠ 0) {c : R} {Q₁ Q₂ : Set R} (hQ₁ : IsCompact Q₁) (hQ₂ : IsCompact Q₂)
    (h₁ : ∀ k : ℕ, ((u ^ ((k : ℤ) * d) : Rˣ) : R) * c ∈ Q₁)
    (h₂ : ∀ k : ℕ, ((u ^ (-(k : ℤ) * d) : Rˣ) : R) * c ∈ Q₂) : c = 0 := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg d
  · have hm : 0 < m := by omega
    have ha : Tendsto (fun k : ℕ => ((u ^ m : Rˣ) : R) ^ k) atTop (𝓝 0) := by
      have := hu.comp (tendsto_id.nsmul_atTop hm)
      refine this.congr fun k => ?_
      simp [Function.comp, smul_eq_mul, pow_mul]
    refine eq_zero_of_inv_pow_mul_mem ha hQ₂ fun k => ?_
    have he : ((u ^ m)⁻¹ ^ k : Rˣ) = u ^ (-(k : ℤ) * (m : ℤ)) := by
      rw [neg_mul, zpow_neg, mul_comm, zpow_mul, zpow_natCast, zpow_natCast, inv_pow]
    rw [he]; exact h₂ k
  · have hm : 0 < m := by omega
    have ha : Tendsto (fun k : ℕ => ((u ^ m : Rˣ) : R) ^ k) atTop (𝓝 0) := by
      have := hu.comp (tendsto_id.nsmul_atTop hm)
      refine this.congr fun k => ?_
      simp [Function.comp, smul_eq_mul, pow_mul]
    refine eq_zero_of_inv_pow_mul_mem ha hQ₁ fun k => ?_
    have he : ((u ^ m)⁻¹ ^ k : Rˣ) = u ^ ((k : ℤ) * -(m : ℤ)) := by
      rw [mul_neg, zpow_neg, mul_comm, zpow_mul, zpow_natCast, zpow_natCast, inv_pow]
    rw [he]; exact h₁ k

end Compact

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The component in the factor `w` of the scalar image of a unit. -/
def componentUnit (π : Sˣ) (w : C.unitary.W) : (C.unitary.B w)ˣ :=
  Units.map ((Pi.evalRingHom C.unitary.B w).comp C.scalar).toMonoidHom π

@[simp] theorem val_componentUnit (π : Sˣ) (w : C.unitary.W) :
    (C.componentUnit π w : C.unitary.B w) = C.scalar (π : S) w := rfl

theorem val_componentUnit_zpow (π : Sˣ) (w : C.unitary.W) (e : ℤ) :
    ((C.componentUnit π w ^ e : (C.unitary.B w)ˣ) : C.unitary.B w) =
      C.scalar ((π ^ e : Sˣ) : S) w := by
  rw [componentUnit, ← map_zpow]; rfl

/-- The diagonal matrix with entry `π ^ e w i` in the factor `w` and the row `i`. -/
def uniformizerDiagonal (π : Sˣ) (e : C.unitary.W → Fin n → ℤ) : GeneralLinear n C.M :=
  Units.map (Matrix.diagonalRingHom (Fin n) C.M).toMonoidHom
    (MulEquiv.piUnits.symm fun i => MulEquiv.piUnits.symm fun w => C.componentUnit π w ^ e w i)

theorem scalarDiagonal_val (π : Sˣ) (e : C.unitary.W → Fin n → ℤ) :
    (C.uniformizerDiagonal π e).val =
      Matrix.diagonal fun i w => ((C.componentUnit π w ^ e w i : (C.unitary.B w)ˣ) :
        C.unitary.B w) := rfl

theorem uniformizerDiagonal_apply (π : Sˣ) (e : C.unitary.W → Fin n → ℤ) (i j : Fin n)
    (w : C.unitary.W) :
    (C.uniformizerDiagonal π e).val i j w =
      if i = j then ((C.componentUnit π w ^ e w i : (C.unitary.B w)ˣ) : C.unitary.B w)
      else 0 := by
  rw [scalarDiagonal_val, Matrix.diagonal_apply]
  split_ifs <;> rfl

theorem scalarDiagonal_zpow (π : Sˣ) (e : C.unitary.W → Fin n → ℤ) (k : ℤ) :
    C.uniformizerDiagonal π e ^ k = C.uniformizerDiagonal π (fun w i => k * e w i) := by
  rw [uniformizerDiagonal, uniformizerDiagonal, ← map_zpow, ← map_zpow]
  congr 2
  funext i
  change (MulEquiv.piUnits.symm fun w => C.componentUnit π w ^ e w i) ^ k = _
  rw [← map_zpow]
  congr 1
  funext w
  change (C.componentUnit π w ^ e w i) ^ k = _
  rw [← zpow_mul, mul_comm]

theorem scalarDiagonal_inv (π : Sˣ) (e : C.unitary.W → Fin n → ℤ) :
    (C.uniformizerDiagonal π e)⁻¹ = C.uniformizerDiagonal π (fun w i => -e w i) := by
  rw [← zpow_neg_one, scalarDiagonal_zpow]
  simp only [neg_one_mul]

/-- The entries of a conjugate by a scalar diagonal matrix. -/
theorem scalarDiagonal_conj_apply (π : Sˣ) (e : C.unitary.W → Fin n → ℤ)
    (y : GeneralLinear n C.M) (i j : Fin n) (w : C.unitary.W) :
    (C.uniformizerDiagonal π e * y * (C.uniformizerDiagonal π e)⁻¹).val i j w =
      ((C.componentUnit π w ^ (e w i - e w j) : (C.unitary.B w)ˣ) : C.unitary.B w) *
        y.val i j w := by
  rw [scalarDiagonal_inv, Units.val_mul, Units.val_mul, scalarDiagonal_val, scalarDiagonal_val]
  have hm := congrFun (Matrix.mul_diagonal
    (fun (i : Fin n) => ((fun (w : C.unitary.W) =>
      ((C.componentUnit π w ^ (-e w i) : (C.unitary.B w)ˣ) : C.unitary.B w)) : C.M))
    ((Matrix.diagonal (fun (i : Fin n) => ((fun (w : C.unitary.W) =>
      ((C.componentUnit π w ^ e w i : (C.unitary.B w)ˣ) : C.unitary.B w)) : C.M)) :
        Matrix (Fin n) (Fin n) C.M) * y.val) i j) w
  rw [Matrix.diagonal_mul] at hm
  rw [hm]
  change ((C.componentUnit π w ^ e w i : (C.unitary.B w)ˣ) : C.unitary.B w) *
      y.val i j w * ((C.componentUnit π w ^ (-e w j) : (C.unitary.B w)ˣ) : C.unitary.B w) = _
  rw [mul_comm _ (((C.componentUnit π w ^ (-e w j) : (C.unitary.B w)ˣ) : C.unitary.B w)),
    ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_eq_sub]

variable {C}

theorem continuous_linearMatrix_entry (i j : Fin n) (w : C.unitary.W) :
    Continuous fun g : C.G => (C.linearMatrix g).val i j w := by
  have h : Continuous fun g : C.G => (C.matrixUnit g).val w :=
    (continuous_apply w).comp (Units.continuous_val.comp C.continuous_matrixUnit)
  exact h.matrix_elem i j

theorem linearMatrix_apply_eq_zero_of_mem_standardLevi (P : StandardLeviShape C.unitary)
    {z : C.G} (hz : z ∈ C.standardLevi P) (w : C.unitary.W) {i j : Fin n}
    (hij : (P.blocks w).coordinateBlock i ≠ (P.blocks w).coordinateBlock j) :
    (C.linearMatrix z).val i j w = 0 :=
  (P.blocks w).apply_eq_zero_of_mem_leviSubgroup ((C.mem_standardLevi_iff P z).mp hz w) hij

/-- Labesse's boundedness criterion: if `t` is scalar diagonal with exponents that separate
the blocks, every element with bounded conjugates by the powers of `t` is block diagonal. -/
theorem boundedConjugatesInLevi_of_scalarDiagonal (P : StandardLeviShape C.unitary) {π : Sˣ}
    (hπ : ∀ w, Tendsto (fun k : ℕ => C.scalar (π : S) w ^ k) atTop (𝓝 0))
    {e : C.unitary.W → Fin n → ℤ}
    (he : ∀ w i j, e w i = e w j →
      (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j)
    {t : C.G} (ht : C.linearMatrix t = C.uniformizerDiagonal π e) :
    BoundedConjugatesInLevi (C.standardLevi P) t := by
  intro y Q hQ hk
  rw [mem_standardLevi_iff]
  intro w
  rw [GeneralLinear.BlockShape.mem_leviSubgroup_iff_apply_eq_zero]
  intro i j hij
  have hd : e w i - e w j ≠ 0 := fun h => hij (he w i j (sub_eq_zero.mp h))
  let φ : C.G → C.unitary.B w := fun g => (C.linearMatrix g).val i j w
  have hφ : Continuous φ := continuous_linearMatrix_entry i j w
  have hconj (k : ℤ) : φ (t ^ k * y * (t ^ k)⁻¹) =
      ((C.componentUnit π w ^ (k * (e w i - e w j)) : (C.unitary.B w)ˣ) : C.unitary.B w) *
        φ y := by
    simp only [φ, map_mul, map_inv, map_zpow, ht, scalarDiagonal_zpow]
    rw [scalarDiagonal_conj_apply, mul_sub]
  change φ y = 0
  refine eq_zero_of_zpow_mul_mem (u := C.componentUnit π w) (hπ w) hd (hQ.image hφ)
    (hQ.image hφ) (fun k => ⟨_, (hk k).1, ?_⟩) (fun k => ⟨_, (hk k).2, ?_⟩)
  · rw [← hconj, zpow_natCast]
  · rw [← hconj, zpow_neg, inv_inv, zpow_natCast]

/-- A scalar diagonal element whose exponents are constant on the blocks is central in
the standard Levi. -/
theorem commute_of_scalarDiagonal [IsTopologicalRing S] [T2Space S] [NeZero n]
    (P : StandardLeviShape C.unitary) {π : Sˣ}
    {e : C.unitary.W → Fin n → ℤ}
    (he : ∀ w i j, (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j →
      e w i = e w j)
    {t : C.G} (ht : C.linearMatrix t = C.uniformizerDiagonal π e) :
    ∀ z ∈ C.standardLevi P, z * t = t * z := by
  intro z hz
  apply linearMatrix_injective
  rw [map_mul, map_mul, ht]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, scalarDiagonal_val]
  ext i j w
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  change (C.linearMatrix z).val i j w *
      ((C.componentUnit π w ^ e w j : (C.unitary.B w)ˣ) : C.unitary.B w) =
    ((C.componentUnit π w ^ e w i : (C.unitary.B w)ˣ) : C.unitary.B w) *
      (C.linearMatrix z).val i j w
  by_cases hij : (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j
  · rw [he w i j hij, mul_comm]
  · rw [linearMatrix_apply_eq_zero_of_mem_standardLevi P hz w hij, zero_mul, mul_zero]

end SimilitudeModel

end Langlands.BaseChange.Unitary
