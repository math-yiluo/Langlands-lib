import Langlands.Covering.KazhdanPatterson.RootLiftConjugation

/-! # Concatenation of the canonical coroot lifts in type A -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL)
open GeneralLinear (monomialRepresentative)
open GeneralLinear.Iwasawa (diagonalUnits)

variable {m : ℕ} {F W : Type*} [Field F] [Group W]
  {q : W →* SpecialLinearGroup (Fin m) F} (e : ℕ) (hq : Function.Surjective q) (he : (e : F) ≠ 0)
  (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ e = 1)

include hc hk he in
/-- Negating a Weyl parameter inverts the canonical lift. -/
theorem rootWeylPowerLift_neg {i j : Fin m} (hij : i ≠ j) (x : Fˣ) :
    rootWeylPowerLift e hq i j hij (-x) = (rootWeylPowerLift e hq i j hij x)⁻¹ := by
  have hneg {a b : Fin m} (hab : a ≠ b) (t : F) :
      transvectionPowerLift e hq hab (-t) = (transvectionPowerLift e hq hab t)⁻¹ :=
    (transvectionPowerHom e hq hc hk he hab).map_inv (Multiplicative.ofAdd t)
  simp only [rootWeylPowerLift, Units.val_neg, inv_neg, hneg, mul_inv_rev, mul_assoc]

/-- The power lift of a coroot between any two distinct type A coordinates. -/
noncomputable def rootCorootPowerLift {i j : Fin m} (hij : i ≠ j) (x : Fˣ) : W :=
  rootWeylPowerLift e hq i j hij x * (rootWeylPowerLift e hq i j hij 1)⁻¹

include hc hk he in
/-- The matrix of a coroot lift is diagonal, with parameters `x` and `x⁻¹` in its two slots. -/
theorem toGL_rootCorootPowerLift {i j : Fin m} (hij : i ≠ j) (x : Fˣ) :
    toGL (q (rootCorootPowerLift e hq hij x)) =
      diagonalUnits (fun k => if k = i then x else if k = j then x⁻¹ else 1) := by
  rw [rootCorootPowerLift, ← rootWeylPowerLift_neg e hq he hc hk hij 1, map_mul,
    rootWeylPowerLift_projects e hq he, rootWeylPowerLift_projects e hq he,
    toGL_rootWeylMatrix_mul_negOne]

include hc hk he in
/-- An unsplit interval coroot lift is the descending product of the two shorter lifts. -/
theorem rootCorootPowerLift_concat {i j k : Fin m} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (x : Fˣ) : rootCorootPowerLift e hq hik x =
      rootCorootPowerLift e hq hjk x * rootCorootPowerLift e hq hij x := by
  let a := rootWeylPowerLift e hq i j hij 1
  let b := rootCorootPowerLift e hq hjk x
  let w := Equiv.swap i j
  let d (t : Fin m) : Fˣ := if t = i then -1 else 1
  have ha : toGL (q a) = monomialRepresentative w d := by
    dsimp only [a]
    rw [rootWeylPowerLift_projects e hq he, toGL_rootWeylMatrix]
    congr 1
    funext t
    simp [d]
  have hA (y : Fˣ) : a * rootWeylPowerLift e hq j k hjk y * a⁻¹ =
      rootWeylPowerLift e hq i k hik y := by
    have hwj : w j = i := Equiv.swap_apply_right _ _
    have hwk : w k = k := Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm
    have hd : d j / d k * y = y := by simp [d, hij.symm, hik.symm]
    simpa only [hwj, hwk, hd] using
      monomial_conj_rootWeylPowerLift e hq hc hk a w d ha j k hjk y
  have hconj : a * b * a⁻¹ = rootCorootPowerLift e hq hik x := by
    let u := rootWeylPowerLift e hq j k hjk
    change a * (u x * (u 1)⁻¹) * a⁻¹ = _
    calc
      _ = (a * u x * a⁻¹) * (a * u 1 * a⁻¹)⁻¹ := by group
      _ = _ := by rw [hA x, hA 1]; rfl
  let d' (t : Fin m) : Fˣ := if t = j then x else if t = k then x⁻¹ else 1
  have hb : toGL (q b⁻¹) = monomialRepresentative 1 d'⁻¹ := by
    dsimp only [b]
    rw [map_inv, map_inv, toGL_rootCorootPowerLift e hq he hc hk, monomialRepresentative,
      map_one, one_mul, map_inv]
  have hd' : d'⁻¹ i / d'⁻¹ j * 1 = x := by simp [d', hij, hik]
  have hB : b⁻¹ * a * b = rootWeylPowerLift e hq i j hij x := by
    simpa only [Equiv.Perm.one_apply, a, inv_inv, hd'] using
      monomial_conj_rootWeylPowerLift e hq hc hk b⁻¹ 1 d'⁻¹ hb i j hij 1
  calc
    rootCorootPowerLift e hq hik x = a * b * a⁻¹ := hconj.symm
    _ = b * (b⁻¹ * a * b) * a⁻¹ := by group
    _ = b * rootCorootPowerLift e hq hij x := by
      rw [hB, rootCorootPowerLift, mul_assoc]

/-- At neighboring coordinates the arbitrary-root lift is the simple-coroot lift. -/
theorem rootCorootPowerLift_simple {r : ℕ} {p : W →* SpecialLinearGroup (Fin (r + 1)) F}
    (hp : Function.Surjective p) (i : Fin r) (x : Fˣ) :
    rootCorootPowerLift e hp (Fin.castSucc_lt_succ (i := i)).ne x =
      (powerMonomialLiftData e hp he).simpleCoroot i x := rfl

variable {A : Type*} [CommGroup A] (H : Fˣ →* Fˣ →* A)

/-- The diagonal value of a skew bilinear symbol is a character. This records the
coroot correction incurred when a determinant coordinate is moved past a gap. -/
def diagonalSymbolCharacter (hH : ∀ x y, H x y * H y x = 1) : Fˣ →* A where
  toFun x := H x x
  map_one' := by rw [map_one]
  map_mul' x y := by
    change H (x * y) (x * y) = H x x * H y y
    simp only [map_mul, MonoidHom.mul_apply]
    calc
      _ = H x x * H y y * (H x y * H y x) := by ac_rfl
      _ = _ := by rw [hH, mul_one]

end Langlands.KazhdanPatterson
