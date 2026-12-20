import Langlands.Endoscopy.Classical.SplitBCJacquetCell

/-!
# The lattice of the integral model of split `SO_{2n+1}`

For an invertible matrix `S` and a subring `O`, `scaledLattice O S` is the lattice `S · Oᴺ`.
A matrix `g` satisfies `S⁻¹ g S ∈ GL_N(O)` exactly when `g v ∈ S · Oᴺ ↔ v ∈ S · Oᴺ` for every
vector `v`. So `SplitBC.integralModel F b n` is the stabilizer of the lattice
`scaledLattice O (latticeScale b F)`, which for `SO_{2n+1}` is `Oⁿ ⊕ O ⊕ (2O)ⁿ`.

For `SO_{2n+1}` the module also proves the dyadic integrality facts for the symmetric pairing
`B(x, y) = x ⬝ᵥ (gram .oddSO n F *ᵥ y) = ∑ᵢ xᵢ y_{rev i}`. If `v` is isotropic, with integral
first `n` coordinates and last `n` coordinates in `2O`, then its middle coordinate lies in
`2O`. Then `B(x, v) / 2` is integral for every `x` in the lattice, and the ratios of pairings
used by a reflection along `v - w` are integral when `B(v, w) / 2` is a unit.
-/

noncomputable section

namespace Langlands.Endoscopy.SplitBC

open GeneralLinear SelfDualBlocks ValuativeRel
open scoped _root_.Matrix

universe u

section Scaled

variable {F : Type u} [Field F] {N : ℕ}

/-- The lattice `S · Oᴺ` of an invertible matrix `S` over a subring `O`: the vectors `v` with
`S⁻¹ v` integral. -/
def scaledLattice (O : Subring F) (S : GeneralLinear N F) : Submodule O (Fin N → F) where
  carrier := {v | ∀ i, (((S⁻¹ : GeneralLinear N F) : Matrix (Fin N) (Fin N) F) *ᵥ v) i ∈ O}
  add_mem' hv hw i := by
    rw [Matrix.mulVec_add, Pi.add_apply]
    exact O.add_mem (hv i) (hw i)
  zero_mem' i := by
    rw [Matrix.mulVec_zero, Pi.zero_apply]
    exact O.zero_mem
  smul_mem' a v hv i := by
    change (((S⁻¹ : GeneralLinear N F) : Matrix (Fin N) (Fin N) F) *ᵥ ((a : F) • v)) i ∈ O
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact O.mul_mem a.2 (hv i)

theorem mem_scaledLattice {O : Subring F} {S : GeneralLinear N F} {v : Fin N → F} :
    v ∈ scaledLattice O S ↔
      ∀ i, (((S⁻¹ : GeneralLinear N F) : Matrix (Fin N) (Fin N) F) *ᵥ v) i ∈ O :=
  Iff.rfl

/-- Products of invertible matrices act on vectors by composition. -/
theorem units_mulVec_mulVec (A B : GeneralLinear N F) (v : Fin N → F) :
    (A : Matrix (Fin N) (Fin N) F) *ᵥ ((B : Matrix (Fin N) (Fin N) F) *ᵥ v) =
      ((A * B : GeneralLinear N F) : Matrix (Fin N) (Fin N) F) *ᵥ v := by
  rw [Matrix.mulVec_mulVec, Units.val_mul]

theorem mulVec_mem_scaledLattice_iff (O : Subring F) (S : GeneralLinear N F)
    (w : Fin N → F) :
    (S : Matrix (Fin N) (Fin N) F) *ᵥ w ∈ scaledLattice O S ↔ ∀ i, w i ∈ O := by
  rw [mem_scaledLattice, units_mulVec_mulVec, inv_mul_cancel, Units.val_one,
    Matrix.one_mulVec]

/-- An integral matrix maps integral vectors to integral vectors. -/
theorem mulVec_mem_of_forall_mem (O : Subring F) {X : Matrix (Fin N) (Fin N) F}
    (hX : ∀ i j, X i j ∈ O) {w : Fin N → F} (hw : ∀ i, w i ∈ O) (i : Fin N) :
    (X *ᵥ w) i ∈ O := by
  change ∑ j, X i j * w j ∈ O
  exact O.sum_mem fun j _ => O.mul_mem (hX i j) (hw j)

/-- A matrix mapping integral vectors to integral vectors is integral. -/
theorem forall_mem_of_forall_mulVec (O : Subring F) {X : Matrix (Fin N) (Fin N) F}
    (h : ∀ w : Fin N → F, (∀ i, w i ∈ O) → ∀ i, (X *ᵥ w) i ∈ O) (i j : Fin N) :
    X i j ∈ O := by
  have hw : ∀ k, (Pi.single j (1 : F) : Fin N → F) k ∈ O := by
    intro k
    by_cases e : k = j
    · subst e
      rw [Pi.single_eq_same]
      exact O.one_mem
    · rw [Pi.single_eq_of_ne e]
      exact O.zero_mem
  have hx := h _ hw i
  rw [Matrix.mulVec_single_one] at hx
  exact hx

/-- `S⁻¹ g S` is integral and invertible over `O` exactly when `g` maps a vector into the
lattice `S · Oᴺ` if and only if the vector lies in it. -/
theorem conj_mem_integralSubgroup_iff (O : Subring F) (S g : GeneralLinear N F) :
    S⁻¹ * g * S ∈ GeneralLinearGroup.integralSubgroup (Fin N) O ↔
      ∀ v : Fin N → F, (g : Matrix (Fin N) (Fin N) F) *ᵥ v ∈ scaledLattice O S ↔
        v ∈ scaledLattice O S := by
  rw [GeneralLinearGroup.mem_integralSubgroup]
  have hinv : (S⁻¹ * g * S)⁻¹ = S⁻¹ * g⁻¹ * S := by group
  rw [hinv]
  constructor
  · rintro ⟨h1, h2⟩ v
    constructor
    · intro hv i
      have e : ((S⁻¹ : GeneralLinear N F) : Matrix (Fin N) (Fin N) F) *ᵥ v =
          ((S⁻¹ * g⁻¹ * S : GeneralLinear N F) : Matrix (Fin N) (Fin N) F) *ᵥ
            (((S⁻¹ : GeneralLinear N F) : Matrix (Fin N) (Fin N) F) *ᵥ
              ((g : Matrix (Fin N) (Fin N) F) *ᵥ v)) := by
        rw [units_mulVec_mulVec, units_mulVec_mulVec,
          show S⁻¹ * g⁻¹ * S * S⁻¹ * g = S⁻¹ by group]
      rw [e]
      exact mulVec_mem_of_forall_mem O h2 hv i
    · intro hv i
      have e : ((S⁻¹ : GeneralLinear N F) : Matrix (Fin N) (Fin N) F) *ᵥ
            ((g : Matrix (Fin N) (Fin N) F) *ᵥ v) =
          ((S⁻¹ * g * S : GeneralLinear N F) : Matrix (Fin N) (Fin N) F) *ᵥ
            (((S⁻¹ : GeneralLinear N F) : Matrix (Fin N) (Fin N) F) *ᵥ v) := by
        rw [units_mulVec_mulVec, units_mulVec_mulVec,
          show S⁻¹ * g * S * S⁻¹ = S⁻¹ * g by group]
      rw [e]
      exact mulVec_mem_of_forall_mem O h1 hv i
  · intro h
    refine ⟨forall_mem_of_forall_mulVec O fun w hw i => ?_,
      forall_mem_of_forall_mulVec O fun w hw i => ?_⟩
    · have hS := (mulVec_mem_scaledLattice_iff O S w).mpr hw
      have hx := (h _).mpr hS i
      rwa [units_mulVec_mulVec, units_mulVec_mulVec] at hx
    · have hS := (mulVec_mem_scaledLattice_iff O S w).mpr hw
      have hgu : (g : Matrix (Fin N) (Fin N) F) *ᵥ
          (((g⁻¹ * S : GeneralLinear N F) : Matrix (Fin N) (Fin N) F) *ᵥ w) =
            (S : Matrix (Fin N) (Fin N) F) *ᵥ w := by
        rw [units_mulVec_mulVec, show g * (g⁻¹ * S) = S by group]
      have hx := (h _).mp (by rw [hgu]; exact hS) i
      rwa [units_mulVec_mulVec, ← mul_assoc] at hx

theorem conj_mem_integralSubgroup_iff' (O : Subring F) (S g : GeneralLinear N F) :
    S⁻¹ * g * S ∈ GeneralLinearGroup.integralSubgroup (Fin N) O ↔
      (∀ v ∈ scaledLattice O S, (g : Matrix (Fin N) (Fin N) F) *ᵥ v ∈ scaledLattice O S) ∧
        ∀ v ∈ scaledLattice O S,
          ((g⁻¹ : GeneralLinear N F) : Matrix (Fin N) (Fin N) F) *ᵥ v ∈ scaledLattice O S := by
  rw [conj_mem_integralSubgroup_iff]
  constructor
  · intro h
    refine ⟨fun v hv => (h v).mpr hv, fun v hv => (h _).mp ?_⟩
    rwa [units_mulVec_mulVec, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  · rintro ⟨h1, h2⟩ v
    refine ⟨fun hv => ?_, h1 v⟩
    have hx := h2 _ hv
    rwa [units_mulVec_mulVec, inv_mul_cancel, Units.val_one, Matrix.one_mulVec] at hx

end Scaled

section Model

open scoped Langlands.PadicField.CanonicalLocalField

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : Family) (n : ℕ)

/-- The integral model is the stabilizer of the lattice `latticeScale b F · Oᴺ`: an element
lies in it exactly when it maps a vector into the lattice if and only if the vector lies in
the lattice. -/
theorem mem_integralModel_iff (g : points b n F.Carrier) :
    g ∈ integralModel F b n ↔
      ∀ v : Index b n → F.Carrier,
        ((g : GeneralLinear (size b n) F.Carrier) : Mat b n F.Carrier) *ᵥ v ∈
            scaledLattice (valuation F.Carrier).integer (latticeScale b F.Carrier) ↔
          v ∈ scaledLattice (valuation F.Carrier).integer (latticeScale b F.Carrier) := by
  rw [integralModel, Subgroup.mem_comap, Subgroup.mem_comap]
  change MulAut.conj (latticeScale b F.Carrier : GeneralLinear (size b n) F.Carrier)⁻¹
    (g : GeneralLinear (size b n) F.Carrier) ∈ _ ↔ _
  rw [MulAut.conj_apply, inv_inv]
  exact conj_mem_integralSubgroup_iff _ _ _

end Model

section Odd

variable {F : Type u} [Field F] [ValuativeRel F] {n : ℕ}

theorem val_lt_size_oddSO (i : Index .oddSO n) : (i : ℕ) < 2 * n + 1 := i.isLt

theorem val_rev_oddSO (i : Index .oddSO n) : (i.rev : ℕ) = 2 * n - i := by
  rw [Fin.val_rev]
  have h : size .oddSO n = 2 * n + 1 := rfl
  have := val_lt_size_oddSO i
  omega

variable (n) in
/-- The middle coordinate of `SO_{2n+1}`. -/
def oddMid : Index .oddSO n := ⟨n, show n < 2 * n + 1 by omega⟩

theorem val_oddMid : ((oddMid n : Index .oddSO n) : ℕ) = n := rfl

theorem rev_oddMid : (oddMid n).rev = oddMid n := by
  ext
  rw [val_rev_oddSO, val_oddMid]
  omega

omit [ValuativeRel F] in
/-- The odd Gram pairing pairs each coordinate with its reverse. -/
theorem oddPairing_eq (x y : Index .oddSO n → F) :
    x ⬝ᵥ (gram .oddSO n F *ᵥ y) = ∑ i, x i * y i.rev := by
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp [gram, Matrix.mulVec, dotProduct]

omit [ValuativeRel F] in
theorem oddPairing_comm (x y : Index .oddSO n → F) :
    x ⬝ᵥ (gram .oddSO n F *ᵥ y) = y ⬝ᵥ (gram .oddSO n F *ᵥ x) := by
  rw [oddPairing_eq, oddPairing_eq]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by
    rw [Fin.revPerm_apply, Fin.rev_rev, mul_comm]

omit [ValuativeRel F] in
/-- A sum over the coordinates of `SO_{2n+1}` of a function invariant under reversal is the
middle term plus twice the sum over the first `n` coordinates. -/
theorem sum_eq_mid_add_two_mul (f : Index .oddSO n → F) (hf : ∀ i, f i.rev = f i) :
    ∑ i, f i = f (oddMid n) + 2 * ∑ i : Index .oddSO n, if (i : ℕ) < n then f i else 0 := by
  have hsplit : ∀ i : Index .oddSO n, f i = ((if (i : ℕ) < n then f i else 0) +
      (if (i : ℕ) = n then f i else 0)) + (if n < (i : ℕ) then f i else 0) := by
    intro i
    rcases lt_trichotomy (i : ℕ) n with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  have hmid : ∑ i : Index .oddSO n, (if (i : ℕ) = n then f i else 0) = f (oddMid n) := by
    rw [Finset.sum_eq_single (oddMid n)]
    · simp [val_oddMid]
    · intro j _ hj
      simp only [ite_eq_right_iff]
      intro h
      exact absurd (Fin.ext h) hj
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hhigh : ∑ i : Index .oddSO n, (if n < (i : ℕ) then f i else 0) =
      ∑ i : Index .oddSO n, (if (i : ℕ) < n then f i else 0) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    rw [Fin.revPerm_apply, hf, val_rev_oddSO]
    have := val_lt_size_oddSO i
    by_cases h : n < (i : ℕ)
    · simp [h, show 2 * n - (i : ℕ) < n by omega]
    · simp [h, show ¬ 2 * n - (i : ℕ) < n by omega]
  rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    hmid, hhigh]
  ring

/-- An element whose square is integral is integral. -/
theorem mem_integer_of_sq_mem {x : F} (h : x ^ 2 ∈ (valuation F).integer) :
    x ∈ (valuation F).integer := by
  change valuation F x ≤ 1
  have h' : valuation F x ^ 2 ≤ 1 := by
    rw [← map_pow]
    exact h
  by_contra hx
  exact absurd h' (not_le.mpr (one_lt_pow' (not_le.mp hx) two_ne_zero))

variable [NeZero (2 : F)]

omit [ValuativeRel F] in
theorem latticeScale_inv_mulVec_apply (b : Family) (v : Index b n → F) (x : Index b n) :
    (((latticeScale b F)⁻¹ : GeneralLinear (size b n) F) *ᵥ v) x =
      (((if n < (x : ℕ) then pinScale b F else 1 : Fˣ)⁻¹ : Fˣ) : F) * v x := by
  simp [Matrix.mulVec, dotProduct, latticeScale, monomial_inv_apply]

variable (n F) in
/-- The lattice `Oⁿ ⊕ O ⊕ (2O)ⁿ = latticeScale .oddSO F · Oᴺ` of `SO_{2n+1}`; over a `p`-adic
field its stabilizer is the integral model (`mem_integralModel_iff`). -/
abbrev oddLattice : Submodule (valuation F).integer (Index .oddSO n → F) :=
  scaledLattice (valuation F).integer (latticeScale .oddSO F)

theorem mem_oddLattice_iff {v : Index .oddSO n → F} :
    v ∈ oddLattice F n ↔ (∀ i : Index .oddSO n, (i : ℕ) ≤ n → v i ∈ (valuation F).integer) ∧
      ∀ i : Index .oddSO n, n < (i : ℕ) → 2⁻¹ * v i ∈ (valuation F).integer := by
  rw [oddLattice, mem_scaledLattice]
  simp only [latticeScale_inv_mulVec_apply]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simpa [not_lt.mpr hi] using h i
    · simpa [hi, pinScale] using h i
  · rintro ⟨h1, h2⟩ i
    by_cases hi : n < (i : ℕ)
    · simpa [hi, pinScale] using h2 i hi
    · simpa [hi] using h1 i (not_lt.mp hi)

/-- For an isotropic vector with integral first `n` coordinates and last `n` coordinates in
`2O`, the middle coordinate lies in `2O`. -/
theorem half_mid_mem_of_isotropic {v : Index .oddSO n → F}
    (hlow : ∀ i : Index .oddSO n, (i : ℕ) < n → v i ∈ (valuation F).integer)
    (hhigh : ∀ i : Index .oddSO n, n < (i : ℕ) → 2⁻¹ * v i ∈ (valuation F).integer)
    (hiso : v ⬝ᵥ (gram .oddSO n F *ᵥ v) = 0) :
    2⁻¹ * v (oddMid n) ∈ (valuation F).integer := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  rw [oddPairing_eq, sum_eq_mid_add_two_mul (fun i => v i * v i.rev)
    (fun i => by simp only [Fin.rev_rev, mul_comm]), rev_oddMid] at hiso
  set T := ∑ i : Index .oddSO n, (if (i : ℕ) < n then v i * v i.rev else 0) with hTdef
  have hT : 2⁻¹ * T ∈ (valuation F).integer := by
    rw [hTdef, Finset.mul_sum]
    refine Subring.sum_mem _ fun i _ => ?_
    by_cases h : (i : ℕ) < n
    · simp only [h, ite_true]
      rw [show 2⁻¹ * (v i * v i.rev) = v i * (2⁻¹ * v i.rev) by ring]
      have := val_lt_size_oddSO i
      exact Subring.mul_mem _ (hlow i h)
        (hhigh i.rev (by rw [val_rev_oddSO]; omega))
    · simp only [h, ite_false, mul_zero]
      exact Subring.zero_mem _
  have hm2 : v (oddMid n) * v (oddMid n) = -(2 * T) := by linear_combination hiso
  have hsq : (2⁻¹ * v (oddMid n)) ^ 2 = -(2⁻¹ * T) := by
    rw [show (2⁻¹ * v (oddMid n)) ^ 2 = 2⁻¹ * 2⁻¹ * (v (oddMid n) * v (oddMid n)) by ring,
      hm2, show (2 : F)⁻¹ * 2⁻¹ * -(2 * T) = -(2⁻¹ * T) * (2⁻¹ * 2) by ring,
      inv_mul_cancel₀ h2, mul_one]
  exact mem_integer_of_sq_mem (by rw [hsq]; exact Subring.neg_mem _ hT)

/-- An isotropic vector with integral first `n` coordinates and last `n` coordinates in `2O`
lies in the lattice. -/
theorem mem_oddLattice_of_isotropic {v : Index .oddSO n → F}
    (hlow : ∀ i : Index .oddSO n, (i : ℕ) < n → v i ∈ (valuation F).integer)
    (hhigh : ∀ i : Index .oddSO n, n < (i : ℕ) → 2⁻¹ * v i ∈ (valuation F).integer)
    (hiso : v ⬝ᵥ (gram .oddSO n F *ᵥ v) = 0) : v ∈ oddLattice F n := by
  have hm := half_mid_mem_of_isotropic hlow hhigh hiso
  refine mem_oddLattice_iff.mpr ⟨fun i hi => ?_, hhigh⟩
  rcases hi.lt_or_eq with h | h
  · exact hlow i h
  · have e : i = oddMid n := Fin.ext h
    subst e
    have h2 : (2 : F) ≠ 0 := two_ne_zero
    rw [show v (oddMid n) = 2 * (2⁻¹ * v (oddMid n)) by field_simp]
    have h2O : (2 : F) ∈ (valuation F).integer := by
      rw [← one_add_one_eq_two]
      exact Subring.add_mem _ (Subring.one_mem _) (Subring.one_mem _)
    exact Subring.mul_mem _ h2O hm

/-- Half the pairing of a lattice vector with a lattice vector whose middle coordinate lies
in `2O` is integral. -/
theorem half_pairing_mem {x v : Index .oddSO n → F} (hx : x ∈ oddLattice F n)
    (hv : v ∈ oddLattice F n) (hm : 2⁻¹ * v (oddMid n) ∈ (valuation F).integer) :
    2⁻¹ * (x ⬝ᵥ (gram .oddSO n F *ᵥ v)) ∈ (valuation F).integer := by
  obtain ⟨hx1, hx2⟩ := mem_oddLattice_iff.mp hx
  obtain ⟨hv1, hv2⟩ := mem_oddLattice_iff.mp hv
  rw [oddPairing_eq, Finset.mul_sum]
  refine Subring.sum_mem _ fun i _ => ?_
  have hi := val_lt_size_oddSO i
  have hr := val_rev_oddSO i
  rcases lt_trichotomy (i : ℕ) n with h | h | h
  · rw [show 2⁻¹ * (x i * v i.rev) = x i * (2⁻¹ * v i.rev) by ring]
    exact Subring.mul_mem _ (hx1 i h.le) (hv2 i.rev (by omega))
  · have e : i = oddMid n := Fin.ext h
    subst e
    rw [rev_oddMid, show 2⁻¹ * (x (oddMid n) * v (oddMid n)) =
      x (oddMid n) * (2⁻¹ * v (oddMid n)) by ring]
    exact Subring.mul_mem _ (hx1 _ le_rfl) hm
  · rw [show 2⁻¹ * (x i * v i.rev) = (2⁻¹ * x i) * v i.rev by ring]
    exact Subring.mul_mem _ (hx2 i h) (hv1 i.rev (by omega))

/-- Half the pairing of a lattice vector with an isotropic lattice vector is integral. -/
theorem half_pairing_mem_of_isotropic {x v : Index .oddSO n → F} (hx : x ∈ oddLattice F n)
    (hv : v ∈ oddLattice F n) (hiso : v ⬝ᵥ (gram .oddSO n F *ᵥ v) = 0) :
    2⁻¹ * (x ⬝ᵥ (gram .oddSO n F *ᵥ v)) ∈ (valuation F).integer := by
  obtain ⟨hv1, hv2⟩ := mem_oddLattice_iff.mp hv
  exact half_pairing_mem hx hv
    (half_mid_mem_of_isotropic (fun i hi => hv1 i hi.le) hv2 hiso)

/-- For isotropic lattice vectors `v`, `w` with `B(v, w) / 2` a unit, the ratio
`B(x, v - w) / B(v, v - w)` is integral for every lattice vector `x`. These are the
coefficients of the reflection along `v - w` carrying `v` to `w`. -/
theorem chord_ratio_mem {v w x : Index .oddSO n → F} (hv : v ∈ oddLattice F n)
    (hw : w ∈ oddLattice F n) (hvi : v ⬝ᵥ (gram .oddSO n F *ᵥ v) = 0)
    (hwi : w ⬝ᵥ (gram .oddSO n F *ᵥ w) = 0)
    (hu : valuation F (2⁻¹ * (v ⬝ᵥ (gram .oddSO n F *ᵥ w))) = 1) (hx : x ∈ oddLattice F n) :
    x ⬝ᵥ (gram .oddSO n F *ᵥ (v - w)) * (v ⬝ᵥ (gram .oddSO n F *ᵥ (v - w)))⁻¹ ∈
      (valuation F).integer := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  set c := 2⁻¹ * (v ⬝ᵥ (gram .oddSO n F *ᵥ w)) with hc
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, map_zero] at hu
    exact zero_ne_one hu
  have e : x ⬝ᵥ (gram .oddSO n F *ᵥ (v - w)) * (v ⬝ᵥ (gram .oddSO n F *ᵥ (v - w)))⁻¹ =
      (2⁻¹ * (x ⬝ᵥ (gram .oddSO n F *ᵥ v)) - 2⁻¹ * (x ⬝ᵥ (gram .oddSO n F *ᵥ w))) *
        (-c)⁻¹ := by
    rw [Matrix.mulVec_sub, dotProduct_sub, dotProduct_sub, hvi, hc]
    field_simp
    ring
  rw [e]
  refine Subring.mul_mem _ (Subring.sub_mem _ (half_pairing_mem_of_isotropic hx hv hvi)
    (half_pairing_mem_of_isotropic hx hw hwi)) ?_
  change valuation F (-c)⁻¹ ≤ 1
  rw [map_inv₀, Valuation.map_neg, hu, inv_one]

end Odd

end Langlands.Endoscopy.SplitBC
