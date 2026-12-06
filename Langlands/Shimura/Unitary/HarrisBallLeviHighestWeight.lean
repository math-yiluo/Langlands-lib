import Langlands.Shimura.Unitary.HarrisBallLeviSplit
import Langlands.Shimura.Unitary.HarrisBallPolynomialAction
import Langlands.Representation.GLHighestWeight.DeterminantTwist

/-! # Polynomial coordinates of a highest-weight action of the ball Levi -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open Matrix Langlands.Representation.GLHighestWeight
open scoped BigOperators

variable {r : ℕ} (e : Fin r → ℕ) (s k : ℤ)

local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "dim" => hwDim (fun _ : Unit => e)
local notation "N" => Matrix (Fin dim) (Fin dim) ℂ
local notation "P" => MvPolynomial (BallLeviVariable r) ℂ
local notation "last" => Fin.last r

private def highestWeightBlockMatrix : Mˣ →* Nˣ :=
  (hwTwist (fun _ : Unit => e) (fun _ => s)).comp (Pi.constMonoidHom Unit Mˣ)

/-- The determinant-twisted polynomial highest-weight action of the positive block, times
an integral scalar character of the negative coordinate. -/
def ballLeviHighestWeightMatrix : (Mˣ × ℂˣ) →* Nˣ :=
  MonoidHom.toHomUnits
    { toFun := fun p => ((p.2 ^ k : ℂˣ) : ℂ) • (highestWeightBlockMatrix e s p.1).val
      map_one' := by simp
      map_mul' := fun p q => by
        change (((p.2 * q.2) ^ k : ℂˣ) : ℂ) • (highestWeightBlockMatrix e s (p.1 * q.1)).val = _
        simp only [mul_zpow, Units.val_mul, _root_.map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [mul_comm ((p.2 ^ k : ℂˣ) : ℂ)] }

/-- The matrix action in terms of the polynomial evaluation and the two scalar twists. -/
theorem ballLeviHighestWeightMatrix_val (g : Mˣ) (z : ℂˣ) :
    (ballLeviHighestWeightMatrix e s k (g, z)).val =
      (((z ^ k : ℂˣ) : ℂ) * (((Matrix.GeneralLinearGroup.det g) ^ s : ℂˣ) : ℂ)) •
        hwEval (fun _ : Unit => e) (fun _ => (g : M)) := by
  change ((z ^ k : ℂˣ) : ℂ) • (hwTwist (fun _ : Unit => e) (fun _ => s) (fun _ => g)).val = _
  rw [hwTwist_apply, smul_smul]
  change (((z ^ k : ℂˣ) : ℂ) * ((∏ _ : Unit, (Matrix.GeneralLinearGroup.det g) ^ s : ℂˣ) : ℂ)) •
    hwEval (fun _ : Unit => e) (fun _ => (g : M)) = _
  simp

private def leviBlockVariable (side : (Fin (r + 1) × Fin (r + 1)) → BallLeviVariable r) :
    Matrix (Fin r) (Fin r) P := Matrix.of fun i j => MvPolynomial.X (side (i.castSucc, j.castSucc))

private def powerOfUnitPolynomial (k : ℤ) (p q : P) : P := p ^ k.toNat * q ^ (-k).toNat

private theorem eval_powerOfUnitPolynomial (k : ℤ) (ev : P →+* ℂ) (p q : P) (u : ℂˣ)
    (hp : ev p = u.val) (hq : ev q = u⁻¹.val) :
    ev (powerOfUnitPolynomial k p q) = (u ^ k : ℂˣ).val := by
  cases k with
  | ofNat m => simp [powerOfUnitPolynomial, hp]
  | negSucc m => simp [powerOfUnitPolynomial, hq, zpow_negSucc, inv_pow]

/-- Polynomials in the entries of the Levi matrix and its inverse giving the action. -/
def ballLeviHighestWeightPolynomials : Matrix (Fin dim) (Fin dim) P :=
  let a := leviBlockVariable (r := r) Sum.inl
  let b := leviBlockVariable (r := r) Sum.inr
  let u : P := MvPolynomial.X (Sum.inl (last, last) : BallLeviVariable r)
  let v : P := MvPolynomial.X (Sum.inr (last, last) : BallLeviVariable r)
  (powerOfUnitPolynomial k u v * powerOfUnitPolynomial s a.det b.det) •
    hwEval (fun _ : Unit => e) (fun _ => a)

/-- Evaluation on block coordinates recovers the highest-weight Levi matrix. -/
theorem eval_ballLeviHighestWeightPolynomials (g : Mˣ) (z : ℂˣ) :
    (ballLeviHighestWeightPolynomials e s k).map
      (MvPolynomial.eval (ballLeviEntries (ballLevi (g : M) (z : ℂ)))) =
        (ballLeviHighestWeightMatrix e s k (g, z)).val := by
  let ev := MvPolynomial.eval (ballLeviEntries (ballLevi (g : M) (z : ℂ)))
  let a := leviBlockVariable (r := r) Sum.inl
  let b := leviBlockVariable (r := r) Sum.inr
  let u : P := MvPolynomial.X (Sum.inl (last, last) : BallLeviVariable r)
  let v : P := MvPolynomial.X (Sum.inr (last, last) : BallLeviVariable r)
  have ha : a.map ev = (g : M) := by
    ext i j
    simp [ev, a, leviBlockVariable, ballLeviEntries]
  have hb : b.map ev = (g⁻¹ : Mˣ).val := by
    ext i j
    simp [ev, b, leviBlockVariable, ballLeviEntries, ballLevi_inv]
  have hu : ev u = z.val := by simp [ev, u, ballLeviEntries]
  have hv : ev v = z⁻¹.val := by simp [ev, v, ballLeviEntries, ballLevi_inv]
  have ha' : ev a.det = (Matrix.GeneralLinearGroup.det g).val := by
    rw [ev.map_det]
    exact congrArg Matrix.det ha
  have hb' : ev b.det = (Matrix.GeneralLinearGroup.det g)⁻¹.val := by
    rw [ev.map_det, ← map_inv (Matrix.GeneralLinearGroup.det : Mˣ →* ℂˣ)]
    exact congrArg Matrix.det hb
  change ((powerOfUnitPolynomial k u v * powerOfUnitPolynomial s a.det b.det) •
    hwEval (fun _ : Unit => e) (fun _ => a)).map ev = _
  rw [Matrix.map_smul' ev _ _ (map_mul ev), ← hwEval_map, ballLeviHighestWeightMatrix_val,
    _root_.map_mul, eval_powerOfUnitPolynomial k ev u v z hu hv,
    eval_powerOfUnitPolynomial s ev a.det b.det (Matrix.GeneralLinearGroup.det g) ha' hb']
  simp only [ha]

/-- The upper triangular positive block acts on the highest-weight line by its diagonal
character, with the scalar character on the negative coordinate. -/
theorem ballLeviHighestWeightMatrix_mulVec_hwVector
    (g : Mˣ) (z : ℂˣ) (hg : g.val.BlockTriangular id)
    (t : Fin r → ℂˣ) (ht : ∀ i, g.val i i = (t i : ℂ)) :
    (ballLeviHighestWeightMatrix e s k (g, z)).val *ᵥ
        (fun j => algebraMap ℚ ℂ (hwVector (fun _ : Unit => e) j)) =
      (((z ^ k : ℂˣ) : ℂ) * ((∏ i, t i ^ ((hwWeight (fun _ : Unit => e) () i : ℤ) + s) : ℂˣ) : ℂ)) •
        (fun j => algebraMap ℚ ℂ (hwVector (fun _ : Unit => e) j)) := by
  change (((z ^ k : ℂˣ) : ℂ) • (hwTwist (fun _ : Unit => e) (fun _ => s) (fun _ => g)).val) *ᵥ _ = _
  rw [Matrix.smul_mulVec, hwTwist_mulVec_hwVector _ _ (fun _ => g) (fun _ => hg)
    (fun _ => t) (fun _ => ht), smul_smul]
  simp

/-- Invariance under the complex positive block is already enough for irreducibility. -/
theorem ballLeviHighestWeightMatrix_irreducible (V : Submodule ℂ (Fin dim → ℂ))
    (hV : ∀ g : Mˣ, ∀ v ∈ V, (ballLeviHighestWeightMatrix e s k (g, 1)).val *ᵥ v ∈ V) :
    V = ⊥ ∨ V = ⊤ := by
  apply hwTwist_irreducible (fun _ : Unit => e) (fun _ => s) V
  intro g v hv
  have h := hV (g ()) v hv
  change (((((1 : ℂˣ) ^ k : ℂˣ) : ℂ) •
    (hwTwist (fun _ : Unit => e) (fun _ => s) (fun _ => g ())).val) *ᵥ v) ∈ V at h
  rw [_root_.one_zpow, Units.val_one, one_smul,
    show (fun _ : Unit => g ()) = g by funext i; cases i; rfl] at h
  exact h

end Langlands.Shimura
