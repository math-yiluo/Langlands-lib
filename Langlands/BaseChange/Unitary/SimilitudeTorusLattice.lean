import Langlands.BaseChange.Unitary.SimilitudeMatrixModel
import Langlands.LocalField.LocalFieldArithmetic
import Langlands.LocalField.RingEquivTransport
import Langlands.AllField.LocalField.Foundation

/-! # Valuation coordinates of the diagonal torus of a similitude group

See `SimilitudeTorusLattice.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open Langlands.GeneralLinear

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

section Ord

/-- The conjugation of a unitary datum preserves the normalized orders of its components. -/
theorem ord_c (w : C.unitary.W) (x : C.unitary.B (C.unitary.bar w)) :
    (C.unitary.localData w).ord (C.unitary.c w x) =
      (C.unitary.localData (C.unitary.bar w)).ord x := by
  unfold LocalFieldData.ord LocalFieldData.discreteValuation
  rw [Langlands.LocalField.normalizedMultiplicativeValuation_map (C.unitary.c w)
    (C.unitary.continuous_c w) (C.unitary.continuous_c_symm w)]

/-- The order of a diagonal entry of a diagonal similitude, read in the matrix coordinates of
its component. -/
theorem diagonalOrd_eq_ord (t : C.T) (w : C.unitary.W) (i : Fin n) :
    C.diagonalOrd t w i = (C.unitary.localData w).ord ((C.toPi t w).val i i) :=
  rfl

theorem toPi_diag_mul (t u : C.T) (w : C.unitary.W) (i : Fin n) :
    (C.toPi (t * u : C.T) w).val i i = (C.toPi t w).val i i * (C.toPi u w).val i i := by
  have ht : Matrix.IsDiag (C.toPi t w).val := (C.mem_T_iff_toPi _).mp t.2 w
  rw [Subgroup.coe_mul, map_mul, Pi.mul_apply, Units.val_mul, Matrix.mul_apply,
    Finset.sum_eq_single i]
  · intro j _ hj
    exact mul_eq_zero_of_left (ht hj.symm) _
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem toPi_diag_ne_zero (t : C.T) (w : C.unitary.W) (i : Fin n) :
    (C.toPi t w).val i i ≠ 0 := by
  have h := C.toPi_diag_mul t t⁻¹ w i
  rw [mul_inv_cancel, Subgroup.coe_one, map_one, Pi.one_apply, Units.val_one,
    Matrix.one_apply_eq] at h
  exact left_ne_zero_of_mul_eq_one h.symm

theorem diagonalOrd_mul_apply (t u : C.T) (w : C.unitary.W) (i : Fin n) :
    C.diagonalOrd (t * u) w i = C.diagonalOrd t w i + C.diagonalOrd u w i := by
  rw [diagonalOrd_eq_ord, C.toPi_diag_mul, LocalFieldData.ord_mul _ (C.toPi_diag_ne_zero t w i)
    (C.toPi_diag_ne_zero u w i)]
  rfl

theorem diagonalOrd_one_apply (w : C.unitary.W) (i : Fin n) : C.diagonalOrd 1 w i = 0 := by
  rw [diagonalOrd_eq_ord, Subgroup.coe_one, map_one, Pi.one_apply, Units.val_one,
    Matrix.one_apply_eq, LocalFieldData.ord_one]

/-- The diagonal orders of a diagonal similitude, as a homomorphism to integers. -/
def diagonalOrdHom (w : C.unitary.W) (i : Fin n) : Additive C.T →+ ℤ where
  toFun t := C.diagonalOrd (Additive.toMul t) w i
  map_zero' := C.diagonalOrd_one_apply w i
  map_add' _ _ := C.diagonalOrd_mul_apply _ _ w i

theorem diagonalOrd_inv_apply (t : C.T) (w : C.unitary.W) (i : Fin n) :
    C.diagonalOrd t⁻¹ w i = -C.diagonalOrd t w i :=
  (C.diagonalOrdHom w i).map_neg (Additive.ofMul t)

/-- Two elements of a local field with product one are both integral exactly when the first has
order zero. -/
theorem mem_integers_and_inv_iff {K : Type*} [Field K] (T : LocalFieldData K) {x y : K}
    (hxy : x * y = 1) : x ∈ T.Integers ∧ y ∈ T.Integers ↔ T.ord x = 0 := by
  have hx : x ≠ 0 := left_ne_zero_of_mul_eq_one hxy
  have hy : y = x⁻¹ := eq_inv_of_mul_eq_one_right hxy
  have hq : (1 : ℝ) < T.residueCardinality := by exact_mod_cast T.residueCardinality_gt_one
  have hint (z : K) (hz : z ≠ 0) : z ∈ T.Integers ↔ 0 ≤ T.ord z := by
    rw [← T.normalizedAbs_le_one_iff_mem_integers, T.normalizedAbs_of_ne_zero hz,
      zpow_le_one_iff_right₀ hq, neg_nonpos]
  subst hy
  rw [hint x hx, hint x⁻¹ (inv_ne_zero hx), T.ord_inv, neg_nonneg]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

theorem toPi_diag_mul_inv (t : C.T) (w : C.unitary.W) (i : Fin n) :
    (C.toPi t w).val i i * (C.toPi (t⁻¹ : C.T) w).val i i = 1 := by
  rw [← C.toPi_diag_mul, mul_inv_cancel, Subgroup.coe_one, map_one, Pi.one_apply, Units.val_one,
    Matrix.one_apply_eq]

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- A diagonal similitude lies in the hyperspecial level exactly when all its diagonal orders
vanish. -/
theorem mem_K_iff_diagonalOrd (t : C.T) :
    (t : C.G) ∈ C.K.subgroup ↔ ∀ w i, C.diagonalOrd t w i = 0 := by
  have hdiag (s : C.T) (w : C.unitary.W) (i j : Fin n) (hij : i ≠ j) :
      (C.toPi s w).val i j = 0 :=
    (C.mem_T_iff_toPi _).mp s.2 w hij
  have hK : (t : C.G) ∈ C.K.subgroup ↔ (C.matrixUnit t).val ∈ C.unitary.order ∧
      (C.matrixUnit (t⁻¹ : C.T)).val ∈ C.unitary.order := by
    rw [Subgroup.coe_inv, map_inv]
    exact Iff.rfl
  rw [hK]
  constructor
  · rintro ⟨h1, h2⟩ w j
    exact (mem_integers_and_inv_iff _ (C.toPi_diag_mul_inv t w j)).mp ⟨h1 w j j, h2 w j j⟩
  · intro h
    have hj (w : C.unitary.W) (j : Fin n) :=
      (mem_integers_and_inv_iff _ (C.toPi_diag_mul_inv t w j)).mpr (h w j)
    refine ⟨fun w i j => ?_, fun w i j => ?_⟩
    · by_cases hij : i = j
      · subst hij
        exact (hj w i).1
      · change (C.toPi t w).val i j ∈ _
        rw [hdiag t w i j hij]
        exact zero_mem _
    · by_cases hij : i = j
      · subst hij
        exact (hj w i).2
      · change (C.toPi (t⁻¹ : C.T) w).val i j ∈ _
        rw [hdiag t⁻¹ w i j hij]
        exact zero_mem _

end Ord

section Symmetric

/-- Conjugation of units from the conjugate component. -/
def conjUnits (w : C.unitary.W) : (C.unitary.B (C.unitary.bar w))ˣ →* (C.unitary.B w)ˣ :=
  Units.map (C.unitary.c w).toRingHom.toMonoidHom

@[simp] theorem conjUnits_val (w : C.unitary.W) (x : (C.unitary.B (C.unitary.bar w))ˣ) :
    (C.conjUnits w x : C.unitary.B w) = C.unitary.c w x :=
  rfl

/-- Diagonal matrices in every component, with the given unit entries. -/
def piDiagonal : (∀ w, Fin n → (C.unitary.B w)ˣ) →* ∀ w, GeneralLinear n (C.unitary.B w) :=
  MonoidHom.pi fun w => Iwasawa.diagonalUnits.comp (Pi.evalMonoidHom _ w)

theorem piDiagonal_val (a : ∀ w, Fin n → (C.unitary.B w)ˣ) (w : C.unitary.W) :
    (C.piDiagonal a w).val = Matrix.diagonal fun i => (a w i : C.unitary.B w) :=
  Iwasawa.diagonalUnits_val _

theorem twistPi_piDiagonal (a : ∀ w, Fin n → (C.unitary.B w)ˣ) :
    C.twistPi (C.piDiagonal a) =
      C.piDiagonal fun w i => (C.conjUnits w (a (C.unitary.bar w) i.rev))⁻¹ := by
  funext w
  apply Units.ext
  ext i j
  rw [C.twistPi_entry, ← Pi.inv_apply (C.piDiagonal a), ← map_inv, C.piDiagonal_val, C.piDiagonal_val, Matrix.diagonal_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp [conjUnits]
  · have h' : j.rev ≠ i.rev := fun h => hij (Fin.rev_injective h).symm
    simp [hij, h']

/-- The diagonal family `a · (c ∘ a ∘ ι)⁻¹`, where `ι` reverses the index and conjugates the
component. -/
def symmetricEntries : (∀ w, Fin n → (C.unitary.B w)ˣ) →* ∀ w, Fin n → (C.unitary.B w)ˣ where
  toFun a w i := a w i * (C.conjUnits w (a (C.unitary.bar w) i.rev))⁻¹
  map_one' := by
    funext w i
    simp
  map_mul' a b := by
    funext w i
    simp only [Pi.mul_apply, map_mul, mul_inv]
    exact mul_mul_mul_comm _ _ _ _

theorem conjUnits_conjUnits (a : ∀ w, Fin n → (C.unitary.B w)ˣ) (w : C.unitary.W) (i : Fin n) :
    C.conjUnits w (C.conjUnits (C.unitary.bar w)
      (a (C.unitary.bar (C.unitary.bar w)) i.rev.rev)) = a w i := by
  apply Units.ext
  rw [conjUnits_val, conjUnits_val, Fin.rev_rev]
  exact C.unitary.c_involutive (fun v => (a v i : C.unitary.B v)) w

theorem twistPi_piDiagonal_symmetricEntries (a : ∀ w, Fin n → (C.unitary.B w)ˣ) :
    C.twistPi (C.piDiagonal (C.symmetricEntries a)) = C.piDiagonal (C.symmetricEntries a) := by
  rw [C.twistPi_piDiagonal]
  congr 1
  funext w i
  change (C.conjUnits w (a (C.unitary.bar w) i.rev *
      (C.conjUnits (C.unitary.bar w) (a (C.unitary.bar (C.unitary.bar w)) i.rev.rev))⁻¹))⁻¹ =
    a w i * (C.conjUnits w (a (C.unitary.bar w) i.rev))⁻¹
  rw [map_mul, map_inv, C.conjUnits_conjUnits, mul_inv_rev, inv_inv, mul_comm]

theorem symmetric_mem (a : ∀ w, Fin n → (C.unitary.B w)ˣ) :
    (MulEquiv.piUnits.symm (C.piDiagonal (C.symmetricEntries a)), (1 : Sˣ)) ∈
      C.adjoint.similitudes :=
  C.mem_similitudes_of_twistPi (by
    rw [inv_one, map_one, map_one, one_mul]
    exact C.twistPi_piDiagonal_symmetricEntries a)

/-- The diagonal similitude of multiplier one with entries `a · (c ∘ a ∘ ι)⁻¹`. -/
def symmetricElement (a : ∀ w, Fin n → (C.unitary.B w)ˣ) : C.G :=
  ⟨_, C.symmetric_mem a⟩

theorem toPi_symmetricElement (a : ∀ w, Fin n → (C.unitary.B w)ˣ) :
    C.toPi (C.symmetricElement a) = C.piDiagonal (C.symmetricEntries a) :=
  MulEquiv.apply_symm_apply MulEquiv.piUnits _

theorem symmetricElement_mem_T (a : ∀ w, Fin n → (C.unitary.B w)ˣ) :
    C.symmetricElement a ∈ C.T := by
  rw [C.mem_T_iff_toPi]
  intro w
  rw [C.toPi_symmetricElement, C.piDiagonal_val]
  exact Matrix.isDiag_diagonal _

theorem diagonalOrd_symmetricElement (a : ∀ w, Fin n → (C.unitary.B w)ˣ) (w : C.unitary.W)
    (i : Fin n) :
    C.diagonalOrd ⟨C.symmetricElement a, C.symmetricElement_mem_T a⟩ w i =
      (C.unitary.localData w).ord (a w i) -
        (C.unitary.localData (C.unitary.bar w)).ord (a (C.unitary.bar w) i.rev) := by
  rw [diagonalOrd_eq_ord]
  change (C.unitary.localData w).ord ((C.toPi (C.symmetricElement a) w).val i i) = _
  rw [C.toPi_symmetricElement, C.piDiagonal_val, Matrix.diagonal_apply_eq]
  change (C.unitary.localData w).ord
    (((a w i * (C.conjUnits w (a (C.unitary.bar w) i.rev))⁻¹ : (C.unitary.B w)ˣ)) :
      C.unitary.B w) = _
  rw [Units.val_mul, Units.val_inv_eq_inv_val, LocalFieldData.ord_mul _ (a w i).ne_zero
    (inv_ne_zero (C.conjUnits w _).ne_zero), LocalFieldData.ord_inv, conjUnits_val, C.ord_c,
    sub_eq_add_neg]

/-- Uniformizer powers in every component. -/
def uniformizerPowers (k : C.unitary.W → Fin n → ℤ) : ∀ w, Fin n → (C.unitary.B w)ˣ :=
  fun w i => (Units.mk0 (C.unitary.localData w).uniformizer (by
    intro h
    have h1 := (C.unitary.localData w).ord_uniformizer
    rw [h] at h1
    simp [LocalFieldData.ord] at h1)) ^ k w i

theorem ord_uniformizerPowers (k : C.unitary.W → Fin n → ℤ) (w : C.unitary.W) (i : Fin n) :
    (C.unitary.localData w).ord (C.uniformizerPowers k w i : C.unitary.B w) = k w i := by
  rw [uniformizerPowers, Units.val_zpow_eq_zpow_val, LocalFieldData.ord_zpow, Units.val_mk0,
    LocalFieldData.ord_uniformizer, mul_one]

/-- A diagonal similitude of multiplier one whose diagonal orders are `k - k ∘ ι`. -/
def latticePoint (k : C.unitary.W → Fin n → ℤ) : C.T :=
  ⟨C.symmetricElement (C.uniformizerPowers k), C.symmetricElement_mem_T _⟩

theorem diagonalOrd_latticePoint (k : C.unitary.W → Fin n → ℤ) (w : C.unitary.W) (i : Fin n) :
    C.diagonalOrd (C.latticePoint k) w i = k w i - k (C.unitary.bar w) i.rev := by
  rw [latticePoint, C.diagonalOrd_symmetricElement, C.ord_uniformizerPowers,
    C.ord_uniformizerPowers]

end Symmetric

section Lattice

variable [IsTopologicalRing S] [T2Space S] [NeZero n] {G : Type*} [Group G] [TopologicalSpace G]

/-- An identification of the torus of a Borel datum with the diagonal similitudes, matching
the torus level with the hyperspecial level. -/
structure TorusChart (B : PrincipalSeries.BorelData G) where
  /-- The identification of the tori. -/
  incl : B.borel.M →* C.T
  surjective : Function.Surjective incl
  mem_torusLevel_iff (t : B.borel.M) : t ∈ B.torusLevel.subgroup ↔ (incl t : C.G) ∈ C.K.subgroup

variable {C} {B : PrincipalSeries.BorelData G} (X : C.TorusChart B)
  (Tc : PrincipalSeries.TorusCoordinates B)

namespace TorusChart

/-- The order of a diagonal entry at a uniformizer value of a cocharacter. -/
def latticeOrd (w : C.unitary.W) (i : Fin n) : Tc.Lattice →+ ℤ where
  toFun τ := C.diagonalOrd (X.incl (Tc.atUniformizer τ)) w i
  map_zero' := by
    simp only [PrincipalSeries.TorusCoordinates.atUniformizer, ofAdd_zero, map_one]
    exact C.diagonalOrd_one_apply w i
  map_add' τ τ' := by
    simp only [PrincipalSeries.TorusCoordinates.atUniformizer, ofAdd_add, map_mul]
    exact C.diagonalOrd_mul_apply _ _ w i

theorem latticeOrd_apply (w : C.unitary.W) (i : Fin n) (τ : Tc.Lattice) :
    X.latticeOrd Tc w i τ = C.diagonalOrd (X.incl (Tc.atUniformizer τ)) w i :=
  rfl

/-- The lattice orders of the valuation of a torus element are its diagonal orders. -/
theorem latticeOrd_valuation (t : B.borel.M) (w : C.unitary.W) (i : Fin n) :
    X.latticeOrd Tc w i (Multiplicative.toAdd (Tc.valuation t)) = C.diagonalOrd (X.incl t) w i := by
  set k : B.borel.M := Tc.uniformizer (Tc.valuation t) * t⁻¹ with hk
  have hkv : k ∈ Tc.valuation.ker := by
    rw [MonoidHom.mem_ker, hk, map_mul, map_inv, Tc.valuation_uniformizer, mul_inv_cancel]
  rw [Tc.ker_valuation, X.mem_torusLevel_iff, C.mem_K_iff_diagonalOrd] at hkv
  have he : Tc.uniformizer (Tc.valuation t) = k * t := by rw [hk, inv_mul_cancel_right]
  rw [latticeOrd_apply, PrincipalSeries.TorusCoordinates.atUniformizer, ofAdd_toAdd, he, map_mul,
    C.diagonalOrd_mul_apply, hkv, zero_add]

/-- A cocharacter is determined by its lattice orders. -/
theorem latticeOrd_injective {τ τ' : Tc.Lattice}
    (h : ∀ w i, X.latticeOrd Tc w i τ = X.latticeOrd Tc w i τ') : τ = τ' := by
  have hz : ∀ w i, X.latticeOrd Tc w i (τ - τ') = 0 := fun w i => by
    rw [map_sub, h, sub_self]
  have hK : Tc.atUniformizer (τ - τ') ∈ B.torusLevel.subgroup := by
    rw [X.mem_torusLevel_iff, C.mem_K_iff_diagonalOrd]
    exact hz
  rw [← Tc.ker_valuation, MonoidHom.mem_ker, PrincipalSeries.TorusCoordinates.atUniformizer,
    Tc.valuation_uniformizer] at hK
  exact sub_eq_zero.mp (ofAdd_eq_one.mp hK)

/-- Every family `k - k ∘ ι` of integers is the family of lattice orders of a cocharacter. -/
theorem exists_latticeOrd_eq (k : C.unitary.W → Fin n → ℤ) :
    ∃ τ : Tc.Lattice, ∀ w i, X.latticeOrd Tc w i τ = k w i - k (C.unitary.bar w) i.rev := by
  obtain ⟨t, ht⟩ := X.surjective (C.latticePoint k)
  refine ⟨Multiplicative.toAdd (Tc.valuation t), fun w i => ?_⟩
  rw [X.latticeOrd_valuation, ht, C.diagonalOrd_latticePoint]

end TorusChart

end Lattice

end SimilitudeModel

end Langlands.BaseChange.Unitary
