import Langlands.Covering.KazhdanPatterson.MonomialLift
import Langlands.Group.GL.UpperTriangularMaximalSolvable
import Langlands.GroupTheory.NilpotentPowerSection

/-! # Canonical transvection lifts and their monomial conjugation -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL transvection transvection_add)
open GeneralLinear (permutation monomialRepresentative transvectionUnit)
open GeneralLinear.Iwasawa (diagonalUnits)

variable {m : ℕ} {F : Type*} [Field F]

private theorem diagonalUnits_mul_transvectionUnit (d : Fin m → Fˣ)
    {i j : Fin m} (hij : i ≠ j) (a : F) :
    diagonalUnits d * transvectionUnit i j hij a =
      transvectionUnit i j hij ((↑(d i / d j) : F) * a) * diagonalUnits d := by
  apply Units.ext
  ext u v
  change (Matrix.diagonal (fun k => ((d k : Fˣ) : F)) * Matrix.transvection i j a) u v =
    (Matrix.transvection i j ((↑(d i / d j) : F) * a) * Matrix.diagonal (fun k => ((d k : Fˣ) : F))) u v
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rcases eq_or_ne u v with rfl | huv
  · have h : ¬ (i = u ∧ j = u) := fun a => hij (a.1.trans a.2.symm)
    simp [Matrix.transvection, h]
  · by_cases h : i = u ∧ j = v
    · obtain ⟨rfl, rfl⟩ := h
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hij, zero_add,
        Matrix.single_apply_same, Units.val_div_eq_div_val]
      rw [mul_right_comm ((d i : F) / (d j : F)) a, div_mul_cancel₀ _ (d j).ne_zero]
    · simp [Matrix.transvection, h, huv]

/-- Monomial conjugation permutes the transvection indices and scales its parameter
by the ratio of the corresponding column units. -/
theorem monomialRepresentative_conj_transvectionUnit (w : Equiv.Perm (Fin m)) (d : Fin m → Fˣ)
    {i j : Fin m} (hij : i ≠ j) (a : F) :
    monomialRepresentative w d * transvectionUnit i j hij a * (monomialRepresentative w d)⁻¹ =
      transvectionUnit (w i) (w j) (w.injective.ne hij) ((↑(d i / d j) : F) * a) := by
  rw [monomialRepresentative, mul_inv_rev]
  calc
    _ = permutation m F w * (diagonalUnits d * transvectionUnit i j hij a * (diagonalUnits d)⁻¹) *
        (permutation m F w)⁻¹ := by group
    _ = _ := by
      rw [diagonalUnits_mul_transvectionUnit, mul_inv_cancel_right,
        GeneralLinear.UpperTriangularMaximalSolvable.permutation_conjugate_transvection]

/-- The monomial conjugation formula in the determinant-one subgroup. -/
theorem monomial_conj_transvection (g : SpecialLinearGroup (Fin m) F)
    (w : Equiv.Perm (Fin m)) (d : Fin m → Fˣ) (hg : toGL g = monomialRepresentative w d)
    {i j : Fin m} (hij : i ≠ j) (a : F) :
    g * transvection hij a * g⁻¹ = transvection (w.injective.ne hij) ((↑(d i / d j) : F) * a) := by
  apply Matrix.SpecialLinearGroup.toGL_injective
  have h₁ : toGL (transvection hij a) = transvectionUnit i j hij a := Units.ext rfl
  have h₂ : toGL (transvection (w.injective.ne hij) ((↑(d i / d j) : F) * a)) =
      transvectionUnit (w i) (w j) (w.injective.ne hij) ((↑(d i / d j) : F) * a) := Units.ext rfl
  rw [map_mul, map_mul, map_inv, hg, h₁, h₂, monomialRepresentative_conj_transvectionUnit]

private theorem sl_transvection_pow {i j : Fin m} (hij : i ≠ j) (a : F) (e : ℕ) :
    (transvection hij a) ^ e = transvection hij ((e : F) * a) := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, ih, ← transvection_add, Nat.cast_succ, add_mul, one_mul]

variable {W : Type*} [Group W] {q : W →* SpecialLinearGroup (Fin m) F}
  (e : ℕ) (hq : Function.Surjective q)

/-- The `e`-th power of a chosen lift of the root element with parameter `e⁻¹ a`. When
`(e : F) ≠ 0` it projects to the root element with parameter `a`
(`transvectionPowerLift_projects`); when `e` vanishes in `F` it projects to the identity. -/
noncomputable def transvectionPowerLift {i j : Fin m} (hij : i ≠ j) (a : F) : W :=
  (hq (transvection hij ((e : F)⁻¹ * a))).choose ^ e

@[simp]
theorem transvectionPowerLift_projects (he : (e : F) ≠ 0) {i j : Fin m} (hij : i ≠ j) (a : F) :
    q (transvectionPowerLift e hq hij a) = transvection hij a := by
  rw [transvectionPowerLift, map_pow, (hq _).choose_spec, sl_transvection_pow,
    ← mul_assoc, mul_inv_cancel₀ he, one_mul]

variable (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ e = 1)

include hc hk in
/-- The power lift can be computed using any lift of the divided parameter. -/
theorem transvectionPowerLift_eq_pow {i j : Fin m} (hij : i ≠ j) (a : F) (y : W)
    (hy : q y = transvection hij ((e : F)⁻¹ * a)) :
    transvectionPowerLift e hq hij a = y ^ e := by
  apply pow_eq_of_map_eq_of_central_kernel e q hc hk
  exact (hq _).choose_spec.trans hy.symm

include hc hk in
/-- A homomorphic lift of the additive root group has these same pointwise values. -/
theorem transvectionPowerLift_eq_of_hom (he : (e : F) ≠ 0) {i j : Fin m} (hij : i ≠ j)
    (s : Multiplicative F →* W) (hs : ∀ a : F, q (s (Multiplicative.ofAdd a)) = transvection hij a)
    (a : F) : transvectionPowerLift e hq hij a = s (Multiplicative.ofAdd a) := by
  rw [transvectionPowerLift_eq_pow e hq hc hk hij a _ (hs ((e : F)⁻¹ * a)), ← map_pow]
  change s (Multiplicative.ofAdd (e • ((e : F)⁻¹ * a))) = s (Multiplicative.ofAdd a)
  rw [nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ he, one_mul]

include hc hk in
/-- Every conjugation taking one root group linearly to another respects the power lifts. -/
theorem conj_transvectionPowerLift (g : W) {i j k l : Fin m} (hij : i ≠ j) (hkl : k ≠ l)
    (d : F) (hg : ∀ a : F, q g * transvection hij a * (q g)⁻¹ = transvection hkl (d * a))
    (a : F) : g * transvectionPowerLift e hq hij a * g⁻¹ = transvectionPowerLift e hq hkl (d * a) := by
  let y := (hq (transvection hij ((e : F)⁻¹ * a))).choose
  have hy : q y = transvection hij ((e : F)⁻¹ * a) := (hq _).choose_spec
  have hgy : q (g * y * g⁻¹) = transvection hkl ((e : F)⁻¹ * (d * a)) := by
    rw [map_mul, map_mul, map_inv, hy, hg, mul_left_comm]
  change g * y ^ e * g⁻¹ = _
  rw [← conj_pow, transvectionPowerLift_eq_pow e hq hc hk hkl (d * a) _ hgy]

include hc hk in
private theorem commute_transvectionPowerLift_same (he : (e : F) ≠ 0)
    {i j : Fin m} (hij : i ≠ j) (a b : F) :
    Commute (transvectionPowerLift e hq hij a) (transvectionPowerLift e hq hij b) := by
  let x := transvectionPowerLift e hq hij a
  let y := transvectionPowerLift e hq hij b
  have h (u : F) : q x * transvection hij u * (q x)⁻¹ = transvection hij (1 * u) := by
    rw [transvectionPowerLift_projects e hq he, one_mul, ← transvection_add,
      add_comm, transvection_add, mul_inv_cancel_right]
  have hxy : x * y * x⁻¹ = y := by
    simpa only [one_mul, y] using conj_transvectionPowerLift e hq hc hk x hij hij 1 h b
  change x * y = y * x
  calc
    _ = (x * y * x⁻¹) * x := by group
    _ = _ := by rw [hxy]

/-- The homomorphic lift of one additive root group with its canonical power values. -/
noncomputable def transvectionPowerHom (he : (e : F) ≠ 0) {i j : Fin m} (hij : i ≠ j) :
    Multiplicative F →* W where
  toFun a := transvectionPowerLift e hq hij a.toAdd
  map_one' := by
    change transvectionPowerLift e hq hij 0 = 1
    have h : q 1 = transvection hij ((e : F)⁻¹ * 0) := by simp
    rw [transvectionPowerLift_eq_pow e hq hc hk hij 0 1 h, one_pow]
  map_mul' a b := by
    let x := transvectionPowerLift e hq hij ((e : F)⁻¹ * a.toAdd)
    let y := transvectionPowerLift e hq hij ((e : F)⁻¹ * b.toAdd)
    have hx : q x = transvection hij ((e : F)⁻¹ * a.toAdd) :=
      transvectionPowerLift_projects e hq he hij _
    have hy : q y = transvection hij ((e : F)⁻¹ * b.toAdd) :=
      transvectionPowerLift_projects e hq he hij _
    have hxy : q (x * y) = transvection hij ((e : F)⁻¹ * (a.toAdd + b.toAdd)) := by
      rw [map_mul, hx, hy, ← transvection_add, mul_add]
    have hcomm : Commute x y := commute_transvectionPowerLift_same e hq hc hk he hij _ _
    change transvectionPowerLift e hq hij (a.toAdd + b.toAdd) =
      transvectionPowerLift e hq hij a.toAdd * transvectionPowerLift e hq hij b.toAdd
    rw [transvectionPowerLift_eq_pow e hq hc hk hij _ (x * y) hxy, hcomm.mul_pow,
      ← transvectionPowerLift_eq_pow e hq hc hk hij a.toAdd x hx,
      ← transvectionPowerLift_eq_pow e hq hc hk hij b.toAdd y hy]

/-- The product of three values of `transvectionPowerLift`. When `(e : F) ≠ 0` it is a lift of
the signed Weyl matrix (`rootWeylPowerLift_projects`). -/
noncomputable def rootWeylPowerLift (i j : Fin m) (hij : i ≠ j) (a : Fˣ) : W :=
  transvectionPowerLift e hq hij (a : F) *
    (transvectionPowerLift e hq hij.symm (-(↑(a⁻¹) : F)) * transvectionPowerLift e hq hij (a : F))

@[simp]
theorem rootWeylPowerLift_projects (he : (e : F) ≠ 0) (i j : Fin m) (hij : i ≠ j) (a : Fˣ) :
    q (rootWeylPowerLift e hq i j hij a) = rootWeylMatrix i j hij a := by
  simp [rootWeylPowerLift, rootWeylMatrix, transvectionPowerLift_projects, he]

include hc hk in
/-- Monomial conjugation of the three root factors also scales the Weyl parameter. -/
theorem monomial_conj_rootWeylPowerLift (g : W) (w : Equiv.Perm (Fin m)) (d : Fin m → Fˣ)
    (hg : toGL (q g) = monomialRepresentative w d) (i j : Fin m) (hij : i ≠ j) (a : Fˣ) :
    g * rootWeylPowerLift e hq i j hij a * g⁻¹ =
      rootWeylPowerLift e hq (w i) (w j) (w.injective.ne hij) (d i / d j * a) := by
  let x := transvectionPowerLift e hq hij (a : F)
  let y := transvectionPowerLift e hq hij.symm (-(↑(a⁻¹) : F))
  have hx := conj_transvectionPowerLift e hq hc hk g hij (w.injective.ne hij) (↑(d i / d j))
    (monomial_conj_transvection (q g) w d hg hij) (a : F)
  have hy := conj_transvectionPowerLift e hq hc hk g hij.symm (w.injective.ne hij.symm) (↑(d j / d i))
    (monomial_conj_transvection (q g) w d hg hij.symm) (-(↑(a⁻¹) : F))
  change g * (x * (y * x)) * g⁻¹ = _
  calc
    _ = (g * x * g⁻¹) * ((g * y * g⁻¹) * (g * x * g⁻¹)) := by group
    _ = _ := by
      rw [show g * x * g⁻¹ = _ from hx, show g * y * g⁻¹ = _ from hy]
      unfold rootWeylPowerLift
      congr 3
      simp [mul_comm, inv_div]

variable {r : ℕ} {p : W →* SpecialLinearGroup (Fin (r + 1)) F}

/-- The normalized Weyl and coroot lifts supplied by the canonical transvection power lifts. -/
noncomputable def powerMonomialLiftData (hp : Function.Surjective p) (he : (e : F) ≠ 0) :
    MonomialLiftData p :=
  MonomialLiftData.ofRootWeylLifts
    (fun i => rootWeylPowerLift e hp i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)).ne)
    (fun i a => rootWeylPowerLift_projects e hp he i.castSucc i.succ _ a)

end Langlands.KazhdanPatterson
