import Langlands.BaseChange.Unitary.SimilitudePrincipalSeries

/-!
# Standard Iwahori subgroups of the similitude model

The standard Iwahori subgroup of the similitude group is the subgroup of the hyperspecial
level `C.K` whose matrix entries strictly below the diagonal lie in the maximal ideal of
every coefficient factor. The standard Iwahori subgroup of a standard Levi is its
intersection with that Levi.
-/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura (CompactOpenLevel)

namespace Langlands.BaseChange.Unitary.SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- In every coefficient factor, the matrix entries strictly below the diagonal have
valuation less than one, that is, lie in the maximal ideal of the integers. -/
def IsLowerIwahori (g : C.G) : Prop :=
  ∀ (w : C.unitary.W) (i j : Fin n), j < i →
    ValuativeRel.valuation (C.unitary.B w) ((C.matrixUnit g).val w i j) < 1

/-- Integral matrices whose entries below the diagonal have valuation less than one are
closed under products. -/
theorem lowerIwahori_mul {w : C.unitary.W} {x y : Matrix (Fin n) (Fin n) (C.unitary.B w)}
    (hx : ∀ i j, ValuativeRel.valuation (C.unitary.B w) (x i j) ≤ 1)
    (hy : ∀ i j, ValuativeRel.valuation (C.unitary.B w) (y i j) ≤ 1)
    (hxl : ∀ i j, j < i → ValuativeRel.valuation (C.unitary.B w) (x i j) < 1)
    (hyl : ∀ i j, j < i → ValuativeRel.valuation (C.unitary.B w) (y i j) < 1)
    (i j : Fin n) (hij : j < i) :
    ValuativeRel.valuation (C.unitary.B w) ((x * y) i j) < 1 := by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_lt _ one_ne_zero fun k _ => ?_
  rw [map_mul]
  by_cases hk : k < i
  · calc ValuativeRel.valuation (C.unitary.B w) (x i k) *
          ValuativeRel.valuation (C.unitary.B w) (y k j)
        ≤ ValuativeRel.valuation (C.unitary.B w) (x i k) * 1 := mul_le_mul' le_rfl (hy k j)
      _ < 1 := by rw [mul_one]; exact hxl i k hk
  · have hjk : j < k := lt_of_lt_of_le hij (not_lt.mp hk)
    calc ValuativeRel.valuation (C.unitary.B w) (x i k) *
          ValuativeRel.valuation (C.unitary.B w) (y k j)
        ≤ 1 * ValuativeRel.valuation (C.unitary.B w) (y k j) := mul_le_mul' (hx i k) le_rfl
      _ < 1 := by rw [one_mul]; exact hyl k j hjk

/-- If an integral matrix has an integral right inverse and its entries below the diagonal
have valuation less than one, the same holds for the inverse: modulo the maximal ideal the
matrix is upper triangular and invertible, so its inverse is upper triangular. -/
theorem lowerIwahori_inv {w : C.unitary.W} {x y : Matrix (Fin n) (Fin n) (C.unitary.B w)}
    (hxy : x * y = 1)
    (hx : ∀ i j, x i j ∈ (C.unitary.localData w).Integers)
    (hy : ∀ i j, y i j ∈ (C.unitary.localData w).Integers)
    (hxl : ∀ i j, j < i → ValuativeRel.valuation (C.unitary.B w) (x i j) < 1)
    (i j : Fin n) (hij : j < i) :
    ValuativeRel.valuation (C.unitary.B w) (y i j) < 1 := by
  classical
  let O := (C.unitary.localData w).Integers
  let X : Matrix (Fin n) (Fin n) O := fun i j => ⟨x i j, hx i j⟩
  let Y : Matrix (Fin n) (Fin n) O := fun i j => ⟨y i j, hy i j⟩
  have hXY : X * Y = 1 := by
    ext a b
    have h := congrFun (congrFun hxy a) b
    rw [Matrix.mul_apply] at h
    rw [Matrix.mul_apply]
    push_cast
    rw [h]
    by_cases hab : a = b
    · subst hab; simp
    · simp [Matrix.one_apply_ne hab]
  let φ := IsLocalRing.residue O
  have hr : X.map φ * Y.map φ = 1 := by
    rw [← Matrix.map_mul, hXY, Matrix.map_one φ (map_zero φ) (map_one φ)]
  have htri : (X.map φ).BlockTriangular id := by
    intro a b hba
    change φ (X a b) = 0
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr (hxl a b hba)
  let _ : Invertible (X.map φ) := invertibleOfRightInverse _ _ hr
  have hinv : (X.map φ)⁻¹ = Y.map φ := Matrix.inv_eq_right_inv hr
  have htri' := Matrix.blockTriangular_inv_of_blockTriangular htri
  rw [hinv] at htri'
  have h0 : φ (Y i j) = 0 := htri' hij
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h0
  exact Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp h0

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- Membership in the hyperspecial level: the matrix and its inverse are integral in every
coefficient factor. -/
theorem mem_K_iff_integral (g : C.G) :
    g ∈ C.K.subgroup ↔
      (∀ w i j, (C.matrixUnit g).val w i j ∈ (C.unitary.localData w).Integers) ∧
        ∀ w i j, ((C.matrixUnit g)⁻¹).val w i j ∈ (C.unitary.localData w).Integers :=
  Iff.rfl

/-- The **standard Iwahori subgroup** of the similitude group: the elements of the
hyperspecial level whose matrix entries strictly below the diagonal lie in the maximal
ideal of every coefficient factor. -/
def iwahori : Subgroup C.G where
  carrier := {g | g ∈ C.K.subgroup ∧ C.IsLowerIwahori g}
  one_mem' := by
    refine ⟨C.K.subgroup.one_mem, fun w i j hij => ?_⟩
    rw [map_one, Units.val_one, Pi.one_apply, Matrix.one_apply_ne (ne_of_gt hij), map_zero]
    exact zero_lt_one
  mul_mem' := by
    rintro g h ⟨hgK, hg⟩ ⟨hhK, hh⟩
    refine ⟨C.K.subgroup.mul_mem hgK hhK, fun w i j hij => ?_⟩
    rw [map_mul, Units.val_mul, Pi.mul_apply]
    exact C.lowerIwahori_mul (fun a b => ((C.mem_K_iff_integral g).mp hgK).1 w a b)
      (fun a b => ((C.mem_K_iff_integral h).mp hhK).1 w a b) (hg w) (hh w) i j hij
  inv_mem' := by
    rintro g ⟨hgK, hg⟩
    refine ⟨C.K.subgroup.inv_mem hgK, fun w i j hij => ?_⟩
    rw [map_inv]
    have hxy : (C.matrixUnit g).val w * ((C.matrixUnit g)⁻¹).val w = 1 := by
      rw [← Pi.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one, Pi.one_apply]
    exact C.lowerIwahori_inv hxy (((C.mem_K_iff_integral g).mp hgK).1 w)
      (((C.mem_K_iff_integral g).mp hgK).2 w) (hg w) i j hij

theorem mem_iwahori_iff (g : C.G) :
    g ∈ C.iwahori ↔ g ∈ C.K.subgroup ∧ C.IsLowerIwahori g := Iff.rfl

theorem iwahori_le_K : C.iwahori ≤ C.K.subgroup := fun _ hg => hg.1

/-- The standard Iwahori subgroup of the standard Levi of shape `P`: its intersection with
the standard Iwahori subgroup of the similitude group. -/
def leviIwahori (P : StandardLeviShape C.unitary) : Subgroup (C.standardLevi P) :=
  C.iwahori.comap (C.standardLevi P).subtype

/-- The Levi level of the hyperspecial level contains the standard Iwahori subgroup of
the Levi. -/
theorem leviIwahori_le_K (P : StandardLeviShape C.unitary) :
    C.leviIwahori P ≤ C.K.subgroup.comap (C.standardLevi P).subtype :=
  fun _ hm => C.iwahori_le_K hm

/-- On the diagonal torus the standard Iwahori subgroup cuts out the torus level: diagonal
matrices have no entries below the diagonal. -/
theorem iwahori_comap_T : C.iwahori.comap C.T.subtype = C.torusLevel.subgroup := by
  ext t
  refine ⟨fun ht => ht.1, fun ht => ⟨ht, fun w i j hij => ?_⟩⟩
  have hdiag := (C.mem_T_iff t.val).mp t.property (ne_of_gt hij)
  have h0 : (C.matrixUnit (C.T.subtype t)).val w i j = 0 := congrFun hdiag w
  rw [h0, map_zero]
  exact zero_lt_one

/-- On the diagonal torus, viewed inside a standard Levi, the standard Iwahori subgroup of
the Levi cuts out the torus level. -/
theorem leviIwahori_comap_torus (P : StandardLeviShape C.unitary) :
    (C.leviIwahori P).comap (Subgroup.inclusion (C.torus_le_standardLevi P)) =
      C.torusLevel.subgroup := by
  rw [← C.iwahori_comap_T]
  rfl

end Langlands.BaseChange.Unitary.SimilitudeModel
