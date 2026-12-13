import Langlands.BaseChange.Unitary.PrincipalSeriesMirrorPermutations
import Langlands.BaseChange.Unitary.SimilitudeIwahori
import Langlands.BaseChange.Unitary.SimilitudeLeviBoundedness
import Langlands.BaseChange.Unitary.SimilitudeTorusLattice
import Langlands.Group.GL.BruhatNormalForm
import Langlands.Group.GL.UpperBruhatCells

/-! # Monomial matrices and the similitude Iwahori -/

noncomputable section

namespace Langlands.BaseChange.Unitary

open Langlands.GeneralLinear Matrix ValuativeRel
open scoped WithZero

/-- A strict integral valuation bound is the weak bound at the preceding exponent. -/
theorem le_exp_sub_one_iff_lt_exp (z : WithZero (Multiplicative ℤ)) (m : ℤ) :
    z ≤ WithZero.exp (m - 1) ↔ z < WithZero.exp m := by
  cases z with
  | zero => exact ⟨fun _ => WithZero.exp_pos, fun _ => zero_le⟩
  | coe z =>
      change WithZero.exp z.toAdd ≤ WithZero.exp (m - 1) ↔ WithZero.exp z.toAdd < WithZero.exp m
      rw [WithZero.exp_le_exp, WithZero.exp_lt_exp]
      omega

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- Diagonal exponent families compatible with inverse adjoint. -/
def IsMirrorExponent (e : C.unitary.W → Fin n → ℤ) : Prop :=
  ∀ w i, e (C.unitary.bar w) i = -e w i.rev

theorem IsMirrorExponent.mul {e f : C.unitary.W → Fin n → ℤ}
    {q : C.unitary.W → Equiv.Perm (Fin n)} (he : C.IsMirrorExponent e)
    (hf : C.IsMirrorExponent f) (hq : C.IsMirrorFamily q) :
    C.IsMirrorExponent (fun w i => e w (q w i) + f w i) := by
  intro w i
  change e (C.unitary.bar w) (q (C.unitary.bar w) i) + f (C.unitary.bar w) i =
    -(e w (q w i.rev) + f w i.rev)
  rw [he, hq, Fin.rev_rev, hf, neg_add]

/-- A monomial matrix is indexed by the image of each column and by the exponent
of its nonzero entry. -/
def monomialPi (π : Sˣ) (p : C.unitary.W → Equiv.Perm (Fin n))
    (e : C.unitary.W → Fin n → ℤ) : ∀ w, GeneralLinear n (C.unitary.B w) :=
  C.permPi p * C.piDiagonal (fun w i => C.componentUnit π w ^ e w i)

theorem monomialPi_entry (π : Sˣ) (p : C.unitary.W → Equiv.Perm (Fin n))
    (e : C.unitary.W → Fin n → ℤ) (w : C.unitary.W) (i j : Fin n) :
    (C.monomialPi π p e w).val i j =
      if i = p w j then (C.componentUnit π w ^ e w j : (C.unitary.B w)ˣ).val else 0 := by
  classical
  change (permutation n (C.unitary.B w) (p w) * C.piDiagonal _ w).val i j = _
  rw [permutation_mul_entry, C.piDiagonal_val, Matrix.diagonal_apply]
  by_cases hij : i = p w j
  · subst i
    simp
  · have h' : (p w)⁻¹ i ≠ j := by
      intro h
      apply hij
      simpa using congrArg (p w) h
    rw [ite_eq_right h', ite_eq_right hij]

theorem monomialPi_mul (π : Sˣ) (p q : C.unitary.W → Equiv.Perm (Fin n))
    (e f : C.unitary.W → Fin n → ℤ) :
    C.monomialPi π p e * C.monomialPi π q f =
      C.monomialPi π (p * q) (fun w i => e w (q w i) + f w i) := by
  funext w
  change (permutation n _ (p w) * Iwasawa.diagonalUnits (fun i => C.componentUnit π w ^ e w i)) *
    (permutation n _ (q w) * Iwasawa.diagonalUnits (fun i => C.componentUnit π w ^ f w i)) =
    permutation n _ (p w * q w) *
      Iwasawa.diagonalUnits (fun i => C.componentUnit π w ^ (e w (q w i) + f w i))
  have h := permutation_mul_diagonalUnits n (q w)
    (fun i => C.componentUnit π w ^ e w (q w i))
  simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h
  rw [mul_assoc, ← mul_assoc (Iwasawa.diagonalUnits _) (permutation n _ (q w)), ← h]
  rw [mul_assoc (permutation n _ (q w)), ← map_mul Iwasawa.diagonalUnits,
    ← mul_assoc, ← map_mul (permutation n _)]
  congr 2
  funext i
  exact (_root_.zpow_add _ _ _).symm

theorem monomialPi_one (π : Sˣ) : C.monomialPi π 1 0 = 1 := by
  funext w
  change permutation n _ 1 * Iwasawa.diagonalUnits (fun _ => C.componentUnit π w ^ (0 : ℤ)) = 1
  simp only [map_one, one_mul, zpow_zero]
  exact map_one Iwasawa.diagonalUnits

theorem monomialPi_inv (π : Sˣ) (p : C.unitary.W → Equiv.Perm (Fin n))
    (e : C.unitary.W → Fin n → ℤ) :
    (C.monomialPi π p e)⁻¹ = C.monomialPi π p⁻¹ (fun w i => -e w ((p w)⁻¹ i)) := by
  apply inv_eq_of_mul_eq_one_right
  rw [C.monomialPi_mul, mul_inv_cancel]
  convert C.monomialPi_one π using 2
  funext w i
  exact add_neg_cancel _

theorem conjUnits_componentUnit (π : Sˣ) (w : C.unitary.W) :
    C.conjUnits w (C.componentUnit π (C.unitary.bar w)) = C.componentUnit π w := by
  apply Units.ext
  exact congrFun ((C.fixedCoefficients (C.scalar (π : S))).2 ⟨_, rfl⟩) w

theorem twistPi_monomialPi (π : Sˣ) {p : C.unitary.W → Equiv.Perm (Fin n)}
    {e : C.unitary.W → Fin n → ℤ} (hp : C.IsMirrorFamily p) (he : C.IsMirrorExponent e) :
    C.twistPi (C.monomialPi π p e) = C.monomialPi π p e := by
  rw [monomialPi, map_mul, C.twistPi_permPi hp, C.twistPi_piDiagonal]
  congr 2
  funext w i
  rw [map_zpow, C.conjUnits_componentUnit, he, Fin.rev_rev, _root_.zpow_neg, inv_inv]

/-- The multiplier-one element attached to mirror-compatible monomial data. -/
def monomialElement (π : Sˣ) {p : C.unitary.W → Equiv.Perm (Fin n)}
    {e : C.unitary.W → Fin n → ℤ} (hp : C.IsMirrorFamily p) (he : C.IsMirrorExponent e) : C.G :=
  ⟨(MulEquiv.piUnits.symm (C.monomialPi π p e), 1), C.mem_similitudes_of_twistPi (by
    rw [inv_one, map_one, map_one, one_mul]
    exact C.twistPi_monomialPi π hp he)⟩

theorem toPi_monomialElement (π : Sˣ) {p : C.unitary.W → Equiv.Perm (Fin n)}
    {e : C.unitary.W → Fin n → ℤ} (hp : C.IsMirrorFamily p) (he : C.IsMirrorExponent e) :
    C.toPi (C.monomialElement π hp he) = C.monomialPi π p e :=
  MulEquiv.apply_symm_apply MulEquiv.piUnits _

theorem monomialPi_conj_entry (π : Sˣ) (p : C.unitary.W → Equiv.Perm (Fin n))
    (e : C.unitary.W → Fin n → ℤ) (g : ∀ w, GeneralLinear n (C.unitary.B w))
    (w : C.unitary.W) (i j : Fin n) :
    ((C.monomialPi π p e * g * (C.monomialPi π p e)⁻¹) w).val (p w i) (p w j) =
      (C.componentUnit π w ^ (e w i - e w j) : (C.unitary.B w)ˣ).val * (g w).val i j := by
  let d : Fin n → (C.unitary.B w)ˣ := fun k => C.componentUnit π w ^ e w k
  change ((permutation n _ (p w) * Iwasawa.diagonalUnits d) * g w *
      (permutation n _ (p w) * Iwasawa.diagonalUnits d)⁻¹).val (p w i) (p w j) = _
  rw [show (permutation n _ (p w) * Iwasawa.diagonalUnits d) * g w *
      (permutation n _ (p w) * Iwasawa.diagonalUnits d)⁻¹ =
      permutation n _ (p w) * (Iwasawa.diagonalUnits d * g w * (Iwasawa.diagonalUnits d)⁻¹) *
        (permutation n _ (p w))⁻¹ by simp only [_root_.mul_inv_rev, mul_assoc],
    permutation_conjugate_entry]
  simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply, BruhatNormalForm.diagonalUnits_conj_apply]
  rw [mul_right_comm, ← Units.val_mul, _root_.zpow_sub]

/-- The mirror-compatible monomial elements form a subgroup of the similitude group. -/
def monomialSubgroup (π : Sˣ) : Subgroup C.G where
  carrier := {g | ∃ p e, C.IsMirrorFamily p ∧ C.IsMirrorExponent e ∧
    C.toPi g = C.monomialPi π p e}
  one_mem' := ⟨1, 0, C.isMirrorFamily_one, fun _ _ => neg_zero.symm, by
    rw [map_one, C.monomialPi_one]⟩
  mul_mem' := by
    rintro a b ⟨p, e, hp, he, ha⟩ ⟨q, f, hq, hf, hb⟩
    refine ⟨p * q, fun w i => e w (q w i) + f w i, hp.mul C hq, he.mul C hf hq, ?_⟩
    rw [map_mul, ha, hb, C.monomialPi_mul]
  inv_mem' := by
    rintro a ⟨p, e, hp, he, ha⟩
    refine ⟨p⁻¹, fun w i => -e w ((p w)⁻¹ i), hp.inv C, ?_, ?_⟩
    · intro w i
      change -e (C.unitary.bar w) ((p (C.unitary.bar w))⁻¹ i) = - -e w ((p w)⁻¹ i.rev)
      rw [he, show (p (C.unitary.bar w))⁻¹ i = ((p w)⁻¹ i.rev).rev from hp.inv C w i, Fin.rev_rev]
    · rw [map_inv, ha, C.monomialPi_inv]

/-- The least integral order required at a matrix entry of the standard Iwahori. -/
def iwahoriOrder (i j : Fin n) : ℤ := if j < i then 1 else 0

theorem valuation_discrete_le_one (w : C.unitary.W) (a : C.unitary.B w) :
    (C.unitary.localData w).discreteValuation a ≤ 1 ↔ valuation (C.unitary.B w) a ≤ 1 := by
  let f := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (C.unitary.B w)
  change f (valuation (C.unitary.B w) a) ≤ 1 ↔ _
  rw [← map_one f]
  exact f.toOrderIso.le_iff_le

theorem valuation_discrete_eq_one (w : C.unitary.W) (a : C.unitary.B w) :
    (C.unitary.localData w).discreteValuation a = 1 ↔ valuation (C.unitary.B w) a = 1 := by
  let f := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (C.unitary.B w)
  change f (valuation (C.unitary.B w) a) = 1 ↔ _
  rw [← map_one f]
  exact f.injective.eq_iff

theorem valuation_discrete_le_exp_neg_one (w : C.unitary.W) (a : C.unitary.B w) :
    (C.unitary.localData w).discreteValuation a ≤ WithZero.exp (-1 : ℤ) ↔
      valuation (C.unitary.B w) a < 1 := by
  let f := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (C.unitary.B w)
  have h : (C.unitary.localData w).discreteValuation a < 1 ↔ valuation (C.unitary.B w) a < 1 := by
    change f (valuation (C.unitary.B w) a) < 1 ↔ _
    rw [← map_one f]
    exact f.toOrderIso.lt_iff_lt
  rw [← h, ← WithZero.exp_zero (M := ℤ)]
  exact le_exp_sub_one_iff_lt_exp _ 0

theorem iwahori_entry_bound_iff (w : C.unitary.W) (i j : Fin n) (a : C.unitary.B w) :
    (C.unitary.localData w).discreteValuation a ≤ WithZero.exp (-iwahoriOrder i j) ↔
      valuation (C.unitary.B w) a ≤ 1 ∧ (j < i → valuation (C.unitary.B w) a < 1) := by
  by_cases h : j < i
  · rw [iwahoriOrder, ite_eq_left h, C.valuation_discrete_le_exp_neg_one]
    exact ⟨fun ha => ⟨ha.le, fun _ => ha⟩, fun ha => ha.2 h⟩
  · rw [iwahoriOrder, ite_eq_right h, neg_zero, WithZero.exp_zero, C.valuation_discrete_le_one]
    simp [h]

theorem mem_iwahori_iff_bounds [IsTopologicalRing S] [T2Space S] [NeZero n] (g : C.G) :
    g ∈ C.iwahori ↔
      (∀ w i j, (C.unitary.localData w).discreteValuation ((C.toPi g w).val i j) ≤
        WithZero.exp (-iwahoriOrder i j)) ∧
      ∀ w i j, valuation (C.unitary.B w) ((C.toPi g⁻¹ w).val i j) ≤ 1 := by
  rw [C.mem_iwahori_iff, C.mem_K_iff_integral]
  simp only [C.iwahori_entry_bound_iff, IsLowerIwahori, C.toPi_val, map_inv]
  exact ⟨fun ⟨⟨hg, hi⟩, hs⟩ => ⟨fun w i j => ⟨hg w i j, hs w i j⟩, hi⟩,
    fun ⟨hg, hi⟩ => ⟨⟨fun w i j => (hg w i j).1, hi⟩, fun w i j => (hg w i j).2⟩⟩

theorem discreteValuation_monomial_conj (π : Sˣ)
    (hπ : ∀ w, (C.unitary.localData w).discreteValuation (C.scalar (π : S) w) =
      WithZero.exp (-1 : ℤ)) (p : C.unitary.W → Equiv.Perm (Fin n))
    (e : C.unitary.W → Fin n → ℤ) (g : ∀ w, GeneralLinear n (C.unitary.B w))
    (w : C.unitary.W) (i j : Fin n) :
    (C.unitary.localData w).discreteValuation
        (((C.monomialPi π p e * g * (C.monomialPi π p e)⁻¹) w).val (p w i) (p w j)) =
      WithZero.exp (e w j - e w i) *
        (C.unitary.localData w).discreteValuation ((g w).val i j) := by
  rw [C.monomialPi_conj_entry, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀,
    C.val_componentUnit, hπ, ← WithZero.exp_zsmul]
  congr 2
  change (e w i - e w j) * (-1) = e w j - e w i
  omega

/-- The entry order that suffices before conjugation by a monomial matrix. -/
def monomialOrder (p : C.unitary.W → Equiv.Perm (Fin n)) (e : C.unitary.W → Fin n → ℤ)
    (w : C.unitary.W) (i j : Fin n) : ℤ :=
  iwahoriOrder (p w i) (p w j) + e w j - e w i

theorem monomialOrder_mul (p q : C.unitary.W → Equiv.Perm (Fin n))
    (e f : C.unitary.W → Fin n → ℤ) (w : C.unitary.W) (i j : Fin n) :
    C.monomialOrder (p * q) (fun v i => e v (q v i) + f v i) w i j =
      C.monomialOrder p e w (q w i) (q w j) + f w j - f w i := by
  simp only [monomialOrder, Pi.mul_apply, Equiv.Perm.mul_apply]
  omega

theorem monomialOrder_add_reverse (p : C.unitary.W → Equiv.Perm (Fin n))
    (e : C.unitary.W → Fin n → ℤ) (w : C.unitary.W) {i j : Fin n} (h : i ≠ j) :
    C.monomialOrder p e w i j + C.monomialOrder p e w j i = 1 := by
  rcases lt_or_gt_of_ne ((p w).injective.ne h) with hij | hij <;>
    simp [monomialOrder, iwahoriOrder, hij, hij.not_gt]

private theorem mem_integralMatrices_of_det {F : Type*} [Field F] [ValuativeRel F]
    {g : GeneralLinear n F} (hg : ∀ i j, g.val i j ∈ 𝒪[F])
    (hdet : valuation F g.val.det = 1) : g ∈ integralMatrices F n := by
  let A : Matrix (Fin n) (Fin n) 𝒪[F] := fun i j => ⟨g.val i j, hg i j⟩
  have hA : (𝒪[F]).subtype.mapMatrix A = g.val := rfl
  have hu : IsUnit A.det := by
    rw [(Valuation.integer.integers (valuation F)).isUnit_iff_valuation_eq_one]
    change valuation F ((𝒪[F]).subtype A.det) = 1
    rw [RingHom.map_det, hA]
    exact hdet
  exact ⟨Matrix.GeneralLinearGroup.mk'' A hu, Units.ext hA⟩

private theorem valuation_det_of_mem_integralMatrices {F : Type*} [Field F] [ValuativeRel F]
    {g : GeneralLinear n F} (hg : g ∈ integralMatrices F n) : valuation F g.val.det = 1 := by
  obtain ⟨A, rfl⟩ := hg
  rw [show (Matrix.GeneralLinearGroup.map (𝒪[F]).subtype A).val.det =
    (𝒪[F]).subtype A.val.det from (RingHom.map_det _ _).symm]
  exact ((Valuation.integer.integers (valuation F)).isUnit_iff_valuation_eq_one).1
    (Matrix.GeneralLinearGroup.det A).isUnit

/-- For an Iwahori element, entry bounds suffice to check whether its monomial
conjugate is still in the Iwahori. The determinant stays a unit in the integer ring. -/
theorem monomial_conj_component_iff [IsTopologicalRing S] [T2Space S] [NeZero n]
    (π : Sˣ) (hπ : ∀ w, (C.unitary.localData w).discreteValuation (C.scalar (π : S) w) =
      WithZero.exp (-1 : ℤ)) {a g : C.G} {p : C.unitary.W → Equiv.Perm (Fin n)}
    {e : C.unitary.W → Fin n → ℤ} (ha : C.toPi a = C.monomialPi π p e) (hg : g ∈ C.iwahori)
    (w : C.unitary.W) :
    (C.toPi (a * g * a⁻¹) w ∈ integralMatrices (C.unitary.B w) n ∧
      ∀ i j, j < i → valuation (C.unitary.B w) ((C.toPi (a * g * a⁻¹) w).val i j) < 1) ↔
      ∀ i j, (C.unitary.localData w).discreteValuation ((C.toPi g w).val i j) ≤
        WithZero.exp (-C.monomialOrder p e w i j) := by
  have hb (i j : Fin n) :
      (C.unitary.localData w).discreteValuation ((C.toPi (a * g * a⁻¹) w).val (p w i) (p w j)) ≤
          WithZero.exp (-iwahoriOrder (p w i) (p w j)) ↔
        (C.unitary.localData w).discreteValuation ((C.toPi g w).val i j) ≤
          WithZero.exp (-C.monomialOrder p e w i j) := by
    have hmul :
        WithZero.exp (-C.monomialOrder p e w i j) * WithZero.exp (e w j - e w i) =
          WithZero.exp (-iwahoriOrder (p w i) (p w j)) := by
      rw [← WithZero.exp_add, monomialOrder]
      congr 1
      omega
    rw [map_mul, map_mul, map_inv, ha, C.discreteValuation_monomial_conj π hπ, ← hmul, mul_comm
      (WithZero.exp (e w j - e w i)), mul_le_mul_iff_left₀ WithZero.exp_pos]
  constructor
  · intro ⟨hint, hstrict⟩ i j
    exact (hb i j).mp ((C.iwahori_entry_bound_iff w _ _ _).mpr
      ⟨(mem_integralMatrices_iff _).mp hint |>.1 _ _, hstrict _ _⟩)
  · intro h
    have hbound (i j : Fin n) : valuation (C.unitary.B w) ((C.toPi (a * g * a⁻¹) w).val i j) ≤ 1 ∧
        (j < i → valuation (C.unitary.B w) ((C.toPi (a * g * a⁻¹) w).val i j) < 1) := by
      obtain ⟨i, rfl⟩ := (p w).surjective i
      obtain ⟨j, rfl⟩ := (p w).surjective j
      exact (C.iwahori_entry_bound_iff w _ _ _).mp ((hb i j).mpr (h i j))
    have hint : C.toPi g w ∈ integralMatrices (C.unitary.B w) n :=
      (mem_integralMatrices_iff _).mpr ((C.mem_K_iff_integral g).mp hg.1 |>.imp
        (fun h => h w) (fun h => h w))
    have hd : (C.toPi (a * g * a⁻¹) w).val.det = (C.toPi g w).val.det := by
      rw [map_mul, map_mul, map_inv]
      change ((C.toPi a w) * (C.toPi g w) * (C.toPi a w)⁻¹).val.det = _
      change (Matrix.GeneralLinearGroup.det (C.toPi a w * C.toPi g w * (C.toPi a w)⁻¹)).val =
        (Matrix.GeneralLinearGroup.det (C.toPi g w)).val
      rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
    exact ⟨mem_integralMatrices_of_det (fun i j => (hbound i j).1)
      (hd ▸ valuation_det_of_mem_integralMatrices hint), fun i j => (hbound i j).2⟩

theorem mem_iwahori_iff_components [IsTopologicalRing S] [T2Space S] [NeZero n] (g : C.G) :
    g ∈ C.iwahori ↔ ∀ w, C.toPi g w ∈ integralMatrices (C.unitary.B w) n ∧
      ∀ i j, j < i → valuation (C.unitary.B w) ((C.toPi g w).val i j) < 1 := by
  rw [C.mem_iwahori_iff, C.mem_K_iff_integral]
  simp only [mem_integralMatrices_iff]
  exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ w => ⟨⟨h₁ w, h₂ w⟩, h₃ w⟩,
    fun h => ⟨⟨fun w => (h w).1.1, fun w => (h w).1.2⟩, fun w => (h w).2⟩⟩

theorem monomial_conj_mem_iwahori_iff [IsTopologicalRing S] [T2Space S] [NeZero n]
    (π : Sˣ) (hπ : ∀ w, (C.unitary.localData w).discreteValuation (C.scalar (π : S) w) =
      WithZero.exp (-1 : ℤ)) {a g : C.G} {p : C.unitary.W → Equiv.Perm (Fin n)}
    {e : C.unitary.W → Fin n → ℤ} (ha : C.toPi a = C.monomialPi π p e) (hg : g ∈ C.iwahori) :
    a * g * a⁻¹ ∈ C.iwahori ↔
      ∀ w i j, (C.unitary.localData w).discreteValuation ((C.toPi g w).val i j) ≤
        WithZero.exp (-C.monomialOrder p e w i j) := by
  rw [C.mem_iwahori_iff_components]
  exact forall_congr' (C.monomial_conj_component_iff π hπ ha hg)

end SimilitudeModel
end Langlands.BaseChange.Unitary
