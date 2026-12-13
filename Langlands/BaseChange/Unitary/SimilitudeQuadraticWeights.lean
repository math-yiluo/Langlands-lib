import Langlands.BaseChange.Unitary.SimilitudeSatakeWeight
import Langlands.BaseChange.Unitary.SimilitudeQuadraticKernel
import Langlands.BaseChange.Unitary.SimilitudeTorusLattice

/-! # Diagonal weights in quadratic multiplier kernels -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

namespace Langlands.BaseChange.Unitary.QuadraticUnitaryCoordinates
open GeneralLinear GeneralLinear.BruhatNormalForm

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (Q : QuadraticUnitaryCoordinates F n)
    (p : ℕ) [Fact p.Prime]

private def entries (a : Q.U.W → Fin n → ℤ) (w : Q.U.W) (i : Fin n) : (Q.U.B w)ˣ :=
  (Units.mk0 (p : Q.U.B w) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) ^ a w i

/-- Diagonal powers in the full matrix group, before imposing the similitude condition. -/
def powers (a : Q.U.W → Fin n → ℤ) : Q.U.H :=
  MulEquiv.piUnits.symm (Q.base.piDiagonal (Q.entries p a))

theorem powers_val (a : Q.U.W → Fin n → ℤ) (w : Q.U.W) :
    (Q.powers p a).val w = Matrix.diagonal fun i => (p : Q.U.B w) ^ a w i := by
  change (Q.base.piDiagonal (Q.entries p a) w).val = _
  rw [SimilitudeModel.piDiagonal_val]
  simp only [entries, Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- The involution reverses the diagonal indices and negates exponents. -/
theorem twist_powers (a : Q.U.W → Fin n → ℤ) :
    Q.U.twist (Q.powers p a) = Q.powers p (fun w i => -a (Q.U.bar w) i.rev) := by
  apply MulEquiv.piUnits.injective
  change Q.base.twistPi (Q.base.piDiagonal (Q.entries p a)) = Q.base.piDiagonal _
  rw [SimilitudeModel.twistPi_piDiagonal]
  apply congrArg Q.base.piDiagonal
  funext w i
  apply Units.ext
  rw [Units.val_inv_eq_inv_val]
  change (Q.U.c w (Q.entries p a (Q.U.bar w) i.rev).val)⁻¹ = _
  simp only [entries, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, Units.val_mk0, map_zpow₀, map_natCast, zpow_neg]

theorem norm_powers (a : Q.U.W → Fin n → ℤ) :
    Q.U.norm (Q.powers p a) = Q.powers p (fun w i => a w i - a (Q.U.bar w) i.rev) := by
  change Q.powers p a * Q.U.twist (Q.powers p a) = _
  rw [twist_powers, powers, powers, powers, ← map_mul, ← map_mul]
  apply congrArg (fun z => MulEquiv.piUnits.symm (Q.base.piDiagonal z))
  funext w i
  simp only [entries, Pi.mul_apply, sub_eq_add_neg, zpow_add]

variable [NeZero n]

open Classical in
/-- The weight vanishes by convention on tuples that do not represent base torus points. -/
def powerWeight (χ : Q.base.UnramifiedCharacter) (a : Q.U.W → Fin n → ℤ) : ℂ :=
  if h : ∃ t : Q.base.T, Q.base.matrixUnit t.val = Q.powers p a then
    Q.base.diagonalWeight χ h.choose else 0

theorem powerWeight_eq (χ : Q.base.UnramifiedCharacter) (a : Q.U.W → Fin n → ℤ)
    (t : Q.base.T) (ht : Q.base.matrixUnit t.val = Q.powers p a) :
    Q.powerWeight p χ a = Q.base.diagonalWeight χ t := by
  have h : ∃ t : Q.base.T, Q.base.matrixUnit t.val = Q.powers p a := ⟨t, ht⟩
  rw [powerWeight, dite_eq_left h]
  exact congrArg _ (Subtype.ext (Q.base.matrixUnit_injective (h.choose_spec.trans ht.symm)))

theorem base_weight (χ : Q.base.UnramifiedCharacter) (a : Q.U.W → Fin n → ℤ)
    (t u : Q.base.G) (ht : Q.base.matrixUnit t = Q.powers p a)
    (hu : ∀ w, MulEquiv.piUnits (Q.base.matrixUnit u) w ∈ upperUnipotent n (Q.U.B w)) :
    Q.base.satakeWeight χ (t * u) = Q.powerWeight p χ a := by
  have hT : t ∈ Q.base.T := by
    apply (Q.base.mem_T_iff _).mpr
    intro i j hij
    funext w
    rw [SimilitudeModel.linearMatrix_apply, ht, powers_val, Matrix.diagonal_apply_ne _ hij]
    rfl
  have hN := (Q.base.mem_N_iff_toPi_mem_piUpper u).mpr ((Subgroup.mem_pi _).mpr fun w _ => hu w)
  exact (Q.base.satakeWeight_torus_radical (IsUnit.mk0 _ two_ne_zero) χ ⟨t,hT⟩ ⟨u,hN⟩).trans
    (Q.powerWeight_eq p χ a ⟨t,hT⟩ ht).symm

theorem upper_weight (χ : Q.base.UnramifiedCharacter) (a : Q.U.W → Fin n → ℤ)
    (t u : Q.upper.multiplier.ker) (ht : Q.linearEquiv t = Q.powers p a)
    (hu : ∀ w, MulEquiv.piUnits (Q.linearEquiv u) w ∈ upperUnipotent n (Q.U.B w)) :
    Q.upper.satakeWeight (Q.datum.normCharacter χ) (t.val * u.val) =
      Q.powerWeight p χ (fun w i => a w i - a (Q.U.bar w) i.rev) := by
  have hT : t.val ∈ Q.upper.T := by
    apply (Q.upper.mem_T_iff _).mpr
    intro i j hij
    funext ⟨l,w⟩
    fin_cases l
    · change (Q.pair (Q.upper.matrixUnit t.val)).1.val w i j = 0
      rw [pair_matrixUnit, ht, powers_val, Matrix.diagonal_apply_ne _ hij]
    · change (Q.pair (Q.upper.matrixUnit t.val)).2.val w i j = 0
      rw [pair_matrixUnit, ht, twist_powers, powers_val, Matrix.diagonal_apply_ne _ hij]
  have hN : u.val ∈ Q.upper.N := by
    apply (Q.upper.mem_N_iff_toPi_mem_piUpper _).mpr
    apply (Subgroup.mem_pi _).mpr
    rintro ⟨l,w⟩ _
    fin_cases l
    · change MulEquiv.piUnits (Q.pair (Q.upper.matrixUnit u.val)).1 w ∈ upperUnipotent n (Q.U.B w)
      rw [pair_matrixUnit]
      exact hu w
    · change MulEquiv.piUnits (Q.pair (Q.upper.matrixUnit u.val)).2 w ∈ upperUnipotent n (Q.U.B w)
      rw [pair_matrixUnit]
      have h := Q.base.twistPi_mem_piUpper (y := MulEquiv.piUnits (Q.linearEquiv u))
        ((Subgroup.mem_pi _).mpr fun w _ => hu w)
      exact h w trivial
  let s : Q.upper.T := ⟨t.val,hT⟩
  have h2 : IsUnit (2 : Q.extension.L) := by
    have h := (IsUnit.mk0 (2 : F) two_ne_zero).map (algebraMap F Q.extension.L)
    rwa [map_ofNat] at h
  refine (Q.upper.satakeWeight_torus_radical h2 (Q.datum.normCharacter χ) s ⟨u.val,hN⟩).trans ?_
  refine (Q.datum.diagonalWeight_norm χ s).trans (Q.powerWeight_eq p χ _ (Q.datum.torusNorm s) ?_).symm
  have h := congrArg Q.pair (congrArg Q.upper.matrixUnit (Q.datum.baseChange_torusNorm s))
  change Q.pair (Q.datum.upper.matrixUnit _) = Q.pair (Q.upper.matrixUnit (Q.datum.norm t.val)) at h
  rw [UnramifiedSimilitudeDatum.baseChange_matrixUnit, pair_ambientExtend, pair_norm, ht, norm_powers] at h
  exact congrArg Prod.fst h

end Langlands.BaseChange.Unitary.QuadraticUnitaryCoordinates
