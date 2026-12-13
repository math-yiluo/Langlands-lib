import Langlands.Covering.KazhdanPatterson.KPSteinbergExponentUniqueness
import Langlands.Covering.KazhdanPatterson.BlockScalarCommutator
import Langlands.Covering.KazhdanPatterson.DeterminantPowerSpecialPair
import Langlands.Covering.KazhdanPatterson.BLSBlockFormulaProof

/-! # The determinant-adjusted commutator on general linear groups -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant scalar scalarToCenter)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection sectionMap inl_injective)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

/-- A common symbol convention and a system of Steinberg kernel characters for
untwisted Kazhdan–Patterson cocycles in all ranks. -/
structure KPCommutatorData {F A : Type} [Field F] [CommGroup A] (H : Fˣ →* Fˣ →* A) where
  exponent : ℕ
  invertible : (exponent : F) ≠ 0
  kills : ∀ a : A, a ^ exponent = 1
  skew : ∀ x y, H y x = (H x y)⁻¹
  central : ∀ r, (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F)
  symbol : ∀ r, (typeASteinbergProjection r F).ker →* A
  defect : ∀ r α x y, symbol r (typeASteinbergDefect α x y) = H⁻¹ x y

namespace KPCommutatorData

variable {F A : Type} [Field F] [CommGroup A] {H : Fˣ →* Fˣ →* A}
  (D : KPCommutatorData H) {r : ℕ}

/-- The cocycle with determinant twist parameter zero. -/
def cocycle (r : ℕ) : CentralTwoCocycle (GeneralLinear r F) A :=
  steinbergKPCocycle (D.central r) (D.symbol r) D.exponent D.invertible D.kills H 0

/-- On commuting matrices this is the commutator of lifts divided by the
pairing of determinants, so that distinct blocks have trivial pairing. -/
def adjusted (g h : GeneralLinear r F) : A :=
  D.cocycle r (g, h) / D.cocycle r (h, g) / H (determinant g) (determinant h)

theorem swap (g h : GeneralLinear r F) : D.adjusted h g = (D.adjusted g h)⁻¹ := by
  unfold adjusted
  rw [D.skew (determinant g) (determinant h)]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ac_rfl

theorem mul_right {g h k : GeneralLinear r F} (h₁ : Commute g h) (h₂ : Commute g k) :
    D.adjusted g (h * k) = D.adjusted g h * D.adjusted g k := by
  let x : Subgroup.centralizer {g} := ⟨h, Subgroup.mem_centralizer_singleton_iff.mpr h₁.symm.eq⟩
  let y : Subgroup.centralizer {g} := ⟨k, Subgroup.mem_centralizer_singleton_iff.mpr h₂.symm.eq⟩
  unfold adjusted
  rw [map_mul, map_mul, div_mul_div_comm]
  exact congrArg (· / _) (map_mul ((D.cocycle r).centralizerCommutatorCharacter g) x y)

theorem mul_left {g h k : GeneralLinear r F} (h₁ : Commute g k) (h₂ : Commute h k) :
    D.adjusted (g * h) k = D.adjusted g k * D.adjusted h k := by
  rw [D.swap k, D.mul_right h₁.symm h₂.symm, mul_inv_rev, mul_comm, D.swap g, D.swap h,
    inv_inv, inv_inv]

@[simp] theorem one_left (g : GeneralLinear r F) : D.adjusted 1 g = 1 := by
  simp [adjusted]

@[simp] theorem one_right (g : GeneralLinear r F) : D.adjusted g 1 = 1 := by
  rw [D.swap, D.one_left, inv_one]

theorem conj (z : GeneralLinear r F) {g h : GeneralLinear r F} (hc : Commute g h) :
    D.adjusted (z * g * z⁻¹) (z * h * z⁻¹) = D.adjusted g h := by
  let σ := D.cocycle r
  let w := sectionMap σ z
  let x := sectionMap σ g
  let y := sectionMap σ h
  have hw (v : σ.Extension) : (MulAut.conj w v).right = z * v.right * z⁻¹ := by
    change projection σ (w * v * w⁻¹) = _
    rw [map_mul, map_mul, map_inv]
    rfl
  have hxy : Commute (MulAut.conj w x).right (MulAut.conj w y).right := by
    rw [hw, hw]
    exact hc.map (MulAut.conj z)
  have he := σ.commutator_of_commute (MulAut.conj w x) (MulAut.conj w y) hxy
  rw [hw, hw, ← map_commutatorElement, σ.commutator_of_commute x y hc] at he
  have hz (a : A) : MulAut.conj w (inl σ a) = inl σ a := by
    rw [MulAut.conj_apply, Subgroup.mem_center_iff.mp (σ.inl_mem_center a) w, mul_inv_cancel_right]
  rw [hz] at he
  have hd (t : GeneralLinear r F) : determinant (z * t * z⁻¹) = determinant t := by
    rw [map_mul, map_mul, map_inv, mul_comm (determinant z), mul_inv_cancel_right]
  unfold adjusted
  rw [hd, hd]
  exact congrArg (· / _) ((inl_injective σ) he.symm)

theorem diagonal (t u : Fin r → Fˣ) :
    D.cocycle r (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u := by
  apply steinbergKPCocycle_diagonal (D.central r) (D.symbol r) D.exponent D.invertible D.kills H 0
    (fun i => D.defect r (TypeARoot.simple i))
  intro x y
  simp only [MonoidHom.inv_apply, D.skew x y, inv_inv, inv_mul_cancel]

theorem scalar_left (a : Fˣ) (g : GeneralLinear r F) :
    D.adjusted (scalar a) g = (H a (determinant g))⁻¹ := by
  have he := scalarCommutatorCharacter_eq H 0 (D.cocycle r) D.diagonal D.skew
    D.exponent D.invertible D.kills a g
  change (D.cocycle r).centralCommutatorCharacter (scalarToCenter a) g /
    H (determinant (scalar a : GeneralLinear r F)) (determinant g) = _
  rw [he, determinant_scalar_eq_pow, map_pow, MonoidHom.pow_apply]
  simp only [mul_zero, zero_add, mul_one, zpow_sub_one, zpow_natCast]
  simp [div_eq_mul_inv, mul_assoc]

/-- The determinant correction removes every cross term in the block formula. -/
theorem blocks (hr : 0 < r) (B : BlockShape r) (x y : B.Levi F) :
    D.adjusted (B.leviEmbedding F x) (B.leviEmbedding F y) =
      ∏ i, D.adjusted (x i) (y i) := by
  have hb (g h : B.Levi F) : D.cocycle r (B.leviEmbedding F g, B.leviEmbedding F h) =
      blockLeviCocycle B (fun i => D.cocycle (B.size i)) H 0 (g, h) :=
    blsBlockFormula hr B (fun i => D.central (B.size i)) (D.central r)
      (fun i => D.symbol (B.size i)) (D.symbol r) D.exponent D.invertible D.kills H 0
      (fun i => typeATorusQuotientProjection_injective F _) (fun a b => by rw [D.skew a b, mul_inv_cancel])
      (fun i => D.defect (B.size i)) (D.defect r) g h
  unfold adjusted
  rw [hb, hb, blockLeviCocycle_apply, blockLeviCocycle_apply, mul_div_mul_comm,
    ← torusCommutatorPairing_apply, torusCommutatorPairing_eq H D.skew]
  simp only [blockInternalCocycle_apply, determinant_leviEmbedding_eq_prod,
    diagonalDeterminant_apply, mul_zero, zero_add, zpow_one, Finset.prod_div_distrib,
    blockDeterminants_apply]
  rw [div_eq_mul_inv _ (∏ i, H (determinant (x i)) (determinant (y i))),
    mul_div_assoc, mul_div_right_comm, div_self', one_mul]
  simp only [div_eq_mul_inv]

end KPCommutatorData
end Langlands.KazhdanPatterson
