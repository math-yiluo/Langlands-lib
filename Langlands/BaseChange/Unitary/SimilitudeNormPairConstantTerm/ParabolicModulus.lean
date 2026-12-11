import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.Haar

/-! # The parabolic modulus on integral and unipotent Levi elements

The modulus of a standard parabolic similitude group is a character of its standard Levi.
It is trivial on the integral points of the Levi, since conjugation by an integral Levi
element preserves the integral points of the parabolic radical. It is also trivial on the
Levi Borel radical: a diagonal unitary similitude with entries `z ^ (rev i - i)` conjugates
an upper unitriangular similitude `u` to a matrix with entries `z ^ (2 (j - i)) u i j`, so
when the powers of `z` tend to zero a suitable conjugate of `u` is integral. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology Filter TopologicalSpace Langlands.Shimura
open scoped NNReal ENNReal

namespace Langlands.BaseChange.Unitary

universe u v r

namespace UnramifiedUnitaryDatum

variable {n : ℕ} (D : UnramifiedUnitaryDatum.{u, v} n)

/-- The matrix order is open. -/
theorem isOpen_coe_order : IsOpen (D.order : Set D.R) := by
  have h : (D.order : Set D.R) = Set.pi Set.univ (fun w : D.W =>
      Set.pi (Set.univ : Set (Fin n)) fun _ =>
        Set.pi (Set.univ : Set (Fin n)) fun _ => ((D.localData w).Integers : Set (D.B w))) := by
    ext x
    constructor
    · intro hx w _ i _ j _
      exact hx w i j
    · intro hx w i j
      exact hx w (Set.mem_univ _) i (Set.mem_univ _) j (Set.mem_univ _)
  rw [h]
  refine isOpen_set_pi Set.finite_univ fun w _ => ?_
  refine isOpen_set_pi Set.finite_univ fun i _ => ?_
  exact isOpen_set_pi Set.finite_univ fun j _ => Valuation.isOpen_integer

end UnramifiedUnitaryDatum

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n)

/-- The diagonal matrix whose `i`-th diagonal entry is the scalar `d i`. -/
def scalarDiagonal (d : Fin n → S) : C.unitary.R :=
  fun w => Matrix.diagonal fun i => C.scalar (d i) w

theorem scalarDiagonal_apply (d : Fin n → S) (w : C.unitary.W) (i j : Fin n) :
    C.scalarDiagonal d w i j = if i = j then C.scalar (d i) w else 0 :=
  Matrix.diagonal_apply _ _ _

theorem scalarDiagonal_mul_apply (d : Fin n → S) (A : C.unitary.R) (w : C.unitary.W)
    (i j : Fin n) : (C.scalarDiagonal d * A) w i j = C.scalar (d i) w * A w i j :=
  Matrix.diagonal_mul _ _ _ _

theorem mul_scalarDiagonal_apply (A : C.unitary.R) (d : Fin n → S) (w : C.unitary.W)
    (i j : Fin n) : (A * C.scalarDiagonal d) w i j = A w i j * C.scalar (d j) w :=
  Matrix.mul_diagonal _ _ _ _

theorem scalarDiagonal_mul (d e : Fin n → S) :
    C.scalarDiagonal d * C.scalarDiagonal e = C.scalarDiagonal (d * e) := by
  funext w
  change Matrix.diagonal (fun i => C.scalar (d i) w) * Matrix.diagonal (fun i => C.scalar (e i) w) =
    Matrix.diagonal (fun i => C.scalar ((d * e) i) w)
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [Pi.mul_apply, map_mul, Pi.mul_apply]

theorem scalarDiagonal_one : C.scalarDiagonal 1 = 1 := by
  funext w
  change Matrix.diagonal _ = 1
  simp only [Pi.one_apply, map_one, Matrix.diagonal_one]

/-- Scalars are fixed by the conjugation of the coefficients. -/
theorem conj_scalar (s : S) (w : C.unitary.W) :
    C.unitary.c w (C.scalar s (C.unitary.bar w)) = C.scalar s w :=
  congrFun ((C.fixedCoefficients (C.scalar s)).2 ⟨s, rfl⟩) w

/-- The adjoint of a scalar diagonal matrix reverses its diagonal. -/
theorem adjoint_scalarDiagonal (d : Fin n → S) :
    C.adjoint (C.scalarDiagonal d) = C.scalarDiagonal fun i => d i.rev := by
  funext w
  ext i j
  rw [C.adjoint_entry, C.scalarDiagonal_apply, C.scalarDiagonal_apply]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, C.conj_scalar]
  · rw [ite_eq_right fun e => h (Fin.rev_inj.1 e).symm, ite_eq_right h, map_zero]

/-- The exponent `rev i - i` of the contracting diagonal similitudes. -/
def contractingExponent (i : Fin n) : ℤ := (i.rev : ℤ) - (i : ℤ)

theorem contractingExponent_add_rev (i : Fin n) :
    contractingExponent i + contractingExponent i.rev = 0 := by
  simp only [contractingExponent, Fin.rev_rev]
  ring

theorem exists_contractingExponent_sub {i j : Fin n} (h : i < j) :
    ∃ m : ℕ, 0 < m ∧ contractingExponent i - contractingExponent j = m := by
  refine ⟨2 * ((j : ℕ) - (i : ℕ)), by have : (i : ℕ) < j := h; omega, ?_⟩
  simp only [contractingExponent, Fin.val_rev]
  have hij : (i : ℕ) < j := h
  push_cast [Nat.cast_sub hij.le, Nat.cast_sub (Nat.succ_le_of_lt i.isLt),
    Nat.cast_sub (Nat.succ_le_of_lt j.isLt)]
  ring

/-- The diagonal unit with entries `z ^ (rev i - i)`. -/
def contractingUnit (z : Sˣ) : C.H where
  val := C.scalarDiagonal fun i => ((z ^ contractingExponent i : Sˣ) : S)
  inv := C.scalarDiagonal fun i => ((z ^ (-contractingExponent i) : Sˣ) : S)
  val_inv := by
    rw [C.scalarDiagonal_mul, ← C.scalarDiagonal_one]
    congr 1
    funext i
    rw [Pi.mul_apply, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
      Pi.one_apply]
  inv_val := by
    rw [C.scalarDiagonal_mul, ← C.scalarDiagonal_one]
    congr 1
    funext i
    rw [Pi.mul_apply, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
      Pi.one_apply]

theorem contractingUnit_mem (z : Sˣ) :
    ((C.contractingUnit z, 1) : C.H × Sˣ) ∈ C.adjoint.similitudes := by
  refine (C.adjoint.mem_similitudes_iff _).mpr ?_
  change C.scalarDiagonal _ * C.adjoint (C.scalarDiagonal _) = C.scalarMatrix ((1 : Sˣ) : S)
  rw [C.adjoint_scalarDiagonal, C.scalarDiagonal_mul, Units.val_one, map_one,
    ← C.scalarDiagonal_one]
  congr 1
  funext i
  rw [Pi.mul_apply, ← Units.val_mul, ← zpow_add, contractingExponent_add_rev, zpow_zero,
    Units.val_one, Pi.one_apply]

/-- The unitary diagonal similitude with entries `z ^ (rev i - i)`. -/
def contractingDiagonal (z : Sˣ) : C.G := ⟨(C.contractingUnit z, 1), C.contractingUnit_mem z⟩

theorem contractingDiagonal_mem_T (z : Sˣ) : C.contractingDiagonal z ∈ C.T := by
  rw [C.mem_T_iff]
  intro i j hij
  funext w
  rw [C.linearMatrix_apply]
  change C.scalarDiagonal _ w i j = 0
  rw [C.scalarDiagonal_apply, ite_eq_right hij]

/-- Conjugation by a contracting diagonal similitude scales the entry `(i, j)` by
`z ^ ((rev i - i) - (rev j - j))`. -/
theorem matrixUnit_contractingDiagonal_conj_apply (z : Sˣ) (g : C.G) (w : C.unitary.W)
    (i j : Fin n) :
    (C.matrixUnit (C.contractingDiagonal z * g * (C.contractingDiagonal z)⁻¹)).val w i j =
      C.scalar ((z ^ (contractingExponent i - contractingExponent j) : Sˣ) : S) w *
        (C.matrixUnit g).val w i j := by
  have h : (C.matrixUnit (C.contractingDiagonal z * g * (C.contractingDiagonal z)⁻¹)).val =
      C.scalarDiagonal (fun i => ((z ^ contractingExponent i : Sˣ) : S)) *
        (C.matrixUnit g).val *
          C.scalarDiagonal (fun i => ((z ^ (-contractingExponent i) : Sˣ) : S)) := by
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, map_inv]
    rfl
  rw [h, C.mul_scalarDiagonal_apply, C.scalarDiagonal_mul_apply, sub_eq_add_neg, zpow_add,
    Units.val_mul, map_mul, Pi.mul_apply]
  ring

/-- Conjugating an upper unitriangular similitude by the contracting diagonal similitudes
of the powers of `y` tends to the identity, when the powers of `y` tend to zero. -/
theorem tendsto_matrixUnit_contractingDiagonal_conj (y : Sˣ)
    (hy : Tendsto (fun k : ℕ => C.scalar ((y ^ k : Sˣ) : S)) atTop (𝓝 0)) {g : C.G}
    (hg : g ∈ C.N) :
    Tendsto (fun k : ℕ =>
      (C.matrixUnit (C.contractingDiagonal (y ^ k) * g * (C.contractingDiagonal (y ^ k))⁻¹)).val)
      atTop (𝓝 1) := by
  rw [C.mem_N_iff] at hg
  refine tendsto_pi_nhds.2 fun w => tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  simp only [C.matrixUnit_contractingDiagonal_conj_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · obtain ⟨m, hm, he⟩ := exists_contractingExponent_sub hij
    have h1 : (1 : C.unitary.R) w i j = 0 := Matrix.one_apply_ne hij.ne
    rw [h1]
    have hk : Tendsto (fun k : ℕ => C.scalar ((y ^ (m * k) : Sˣ) : S) w) atTop (𝓝 0) :=
      ((continuous_apply w).tendsto 0).comp
        (hy.comp (tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k hm) tendsto_id))
    have hk' := hk.mul_const ((C.matrixUnit g).val w i j)
    rw [zero_mul] at hk'
    refine hk'.congr fun k => ?_
    rw [he, zpow_natCast, ← pow_mul, Nat.mul_comm k m]
  · simp only [sub_self, zpow_zero, Units.val_one, map_one, Pi.one_apply, hg.2 w i, one_mul,
      Matrix.one_apply_eq]
    exact tendsto_const_nhds
  · have h1 : (1 : C.unitary.R) w i j = 0 := Matrix.one_apply_ne hij.ne'
    simp only [hg.1 w i j hij, mul_zero, h1]
    exact tendsto_const_nhds

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- Every upper unitriangular similitude has an integral conjugate by a contracting diagonal
similitude, when the powers of `y` tend to zero. -/
theorem eventually_contractingDiagonal_conj_mem_K (y : Sˣ)
    (hy : Tendsto (fun k : ℕ => C.scalar ((y ^ k : Sˣ) : S)) atTop (𝓝 0)) {g : C.G}
    (hg : g ∈ C.N) :
    ∀ᶠ k : ℕ in atTop,
      C.contractingDiagonal (y ^ k) * g * (C.contractingDiagonal (y ^ k))⁻¹ ∈ C.K.subgroup := by
  have hO : (C.unitary.order : Set C.unitary.R) ∈ 𝓝 (1 : C.unitary.R) :=
    C.unitary.isOpen_coe_order.mem_nhds C.unitary.order.one_mem
  have h1 := (C.tendsto_matrixUnit_contractingDiagonal_conj y hy hg).eventually_mem hO
  have h2 := (C.tendsto_matrixUnit_contractingDiagonal_conj y hy (C.N.inv_mem hg)).eventually_mem hO
  filter_upwards [h1, h2] with k hk1 hk2
  refine (C.mem_K_iff _).2 ⟨hk1, ?_⟩
  rw [← map_inv]
  have he : (C.contractingDiagonal (y ^ k) * g * (C.contractingDiagonal (y ^ k))⁻¹)⁻¹ =
      C.contractingDiagonal (y ^ k) * g⁻¹ * (C.contractingDiagonal (y ^ k))⁻¹ := by group
  rw [he]
  exact hk2

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

variable (P : StandardLeviShape C.unitary)

theorem parabolicModulus_mul (m₁ m₂ : C.standardLevi P) :
    C.parabolicModulus P (m₁ * m₂) = C.parabolicModulus P m₁ * C.parabolicModulus P m₂ := by
  rw [C.parabolicModulus_eq, C.parabolicModulus_eq, C.parabolicModulus_eq]
  have h : C.parabolicConj P (m₁ * m₂) = (C.parabolicConj P m₂).trans (C.parabolicConj P m₁) := by
    refine ContinuousMulEquiv.ext fun x => Subtype.ext ?_
    change (m₁.val * m₂.val) * x.val * (m₁.val * m₂.val)⁻¹ =
      m₁.val * (m₂.val * x.val * m₂.val⁻¹) * m₁.val⁻¹
    group
  rw [h, mulEquivHaarChar_trans, mul_comm]

/-- The parabolic radical Haar measure gives the integral points volume one. -/
theorem parabolicRadicalHaar_level :
    C.parabolicRadicalHaar P ((C.parabolicRadicalLevel P).subgroup : Set (C.parabolicRadical P)) =
      1 :=
  Measure.haarMeasure_self

/-- The parabolic modulus is trivial on integral Levi elements. -/
theorem parabolicModulus_eq_one_of_mem_K (m : C.standardLevi P) (hm : m.val ∈ C.K.subgroup) :
    C.parabolicModulus P m = 1 := by
  let K := C.K.subgroup
  have hpre : C.parabolicConj P m ⁻¹'
      ((C.parabolicRadicalLevel P).subgroup : Set (C.parabolicRadical P)) =
      (C.parabolicRadicalLevel P).subgroup := by
    ext u
    change m.val * u.val * m.val⁻¹ ∈ K ↔ u.val ∈ K
    constructor
    · intro h
      have hu := K.mul_mem (K.mul_mem (K.inv_mem hm) h) hm
      have he : m.val⁻¹ * (m.val * u.val * m.val⁻¹) * m.val = u.val := by group
      rwa [he] at hu
    · intro hu
      exact K.mul_mem (K.mul_mem hm hu) (K.inv_mem hm)
  have h := mulEquivHaarChar_smul_preimage (C.parabolicRadicalHaar P)
    (X := ((C.parabolicRadicalLevel P).subgroup : Set (C.parabolicRadical P)))
    (C.parabolicConj P m)
  rw [hpre, C.parabolicRadicalHaar_level] at h
  rw [C.parabolicModulus_eq]
  simpa [ENNReal.smul_def] using h

theorem parabolicModulus_one : C.parabolicModulus P 1 = 1 :=
  C.parabolicModulus_eq_one_of_mem_K P 1 C.K.subgroup.one_mem

/-- The parabolic modulus is invariant under conjugation in the Levi. -/
theorem parabolicModulus_conj (m g : C.standardLevi P) :
    C.parabolicModulus P (m * g * m⁻¹) = C.parabolicModulus P g := by
  rw [C.parabolicModulus_mul, C.parabolicModulus_mul, mul_comm (C.parabolicModulus P m),
    mul_assoc, ← C.parabolicModulus_mul, mul_inv_cancel, C.parabolicModulus_one, mul_one]

/-- The parabolic modulus is trivial on the Levi Borel radical, when some unit has powers
tending to zero. -/
theorem parabolicModulus_eq_one_of_mem_leviBorelRadical (y : Sˣ)
    (hy : Tendsto (fun k : ℕ => C.scalar ((y ^ k : Sˣ) : S)) atTop (𝓝 0))
    (v : C.standardLevi P) (hv : v.val ∈ C.leviBorelRadical P) :
    C.parabolicModulus P v = 1 := by
  obtain ⟨k, hk⟩ :=
    (C.eventually_contractingDiagonal_conj_mem_K y hy (C.leviBorelRadical_le_N P hv)).exists
  let t : C.standardLevi P :=
    ⟨C.contractingDiagonal (y ^ k), C.torus_le_standardLevi P (C.contractingDiagonal_mem_T _)⟩
  rw [← C.parabolicModulus_conj P t v]
  exact C.parabolicModulus_eq_one_of_mem_K P _ hk

/-- Conjugation by a Levi element of trivial modulus preserves the parabolic radical Haar
measure. -/
theorem map_parabolicConj_of_parabolicModulus_eq_one (m : C.standardLevi P)
    (hm : C.parabolicModulus P m = 1) :
    (C.parabolicRadicalHaar P).map (C.parabolicConj P m) = C.parabolicRadicalHaar P := by
  have h := mulEquivHaarChar_smul_map (C.parabolicRadicalHaar P) (C.parabolicConj P m)
  rwa [← C.parabolicModulus_eq, hm, one_smul] at h

end SimilitudeModel

end Langlands.BaseChange.Unitary
