import Langlands.Shimura.Coefficients.TateFrameFilteredWeight

/-! # Local Tate frames under an isomorphism of local fields -/

noncomputable section

open Module.End Langlands.LinearAlgebra Langlands.AbelianScheme
open scoped TensorProduct

namespace Langlands.Shimura.AlgebraInvolution

variable {A : Type} [Ring A] [Algebra ℚ A] {σ : AlgebraInvolution ℚ A}
  {L M : Type} [Field L] [Algebra ℚ L] [Field M] [Algebra ℚ M]
  {V : Type*} [AddCommGroup V] [Module ℚ V] [Module M V]
  (u : L ≃ₐ[ℚ] M) (c : L ⊗[ℚ] A ≃ₗ[ℚ] V)
  (hc : ∀ l x, c (l • x) = u l • c x)

/-- Turn a rational frame respecting the field comparison into a frame linear
over the field of the Tate module. -/
def localTateFrame (hc : ∀ l x, c (l • x) = u l • c x) : M ⊗[ℚ] A ≃ₗ[M] V := by
  let E := Algebra.TensorProduct.congr u (AlgEquiv.refl : A ≃ₐ[ℚ] A)
  let d := E.symm.toLinearEquiv.trans c
  refine { d.toAddEquiv with map_smul' := ?_ }
  intro t x
  change c (changeCoefficients u.symm.toAlgHom (t • x)) =
    t • c (changeCoefficients u.symm.toAlgHom x)
  rw [Algebra.smul_def, _root_.map_mul, changeCoefficients_scalar, ← Algebra.smul_def, hc]
  exact congrArg (fun r : M => r • c (changeCoefficients u.symm.toAlgHom x))
    (u.apply_symm_apply t)

include hc in
private theorem localTateFrame_right (a : σ.Points L) (T : Module.End M V)
    (h : ∀ x, T (c x) = c (x * (a.val.1 : L ⊗[ℚ] A))) (x : M ⊗[ℚ] A) :
    T (localTateFrame u c hc x) = localTateFrame u c hc
      (x * ((σ.pointsMap u.toAlgHom a).val.1 : M ⊗[ℚ] A)) := by
  let E := Algebra.TensorProduct.congr u (AlgEquiv.refl : A ≃ₐ[ℚ] A)
  change T (c (E.symm x)) = c (E.symm (x * E (a.val.1 : L ⊗[ℚ] A)))
  rw [h, _root_.map_mul E.symm, E.symm_apply_apply]

variable {D Y : Type*} [AddCommGroup D] [Module M D] [AddCommGroup Y] [Module M Y]
  {K S W : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ] [Field S] [Algebra ℚ S]
  [Algebra K S] [Algebra S ℂ] [IsScalarTower K S ℂ] [AddCommGroup W] [Module K W]
  [Algebra M ℂ]

omit [Algebra K ℂ] [Algebra S ℂ] [IsScalarTower K S ℂ] [Algebra M ℂ] in
private theorem actVia_fieldComparison (ρ : (σ.baseChange K).AlgebraicRepresentation W)
    (φ : L →ₐ[ℚ] S) (a : σ.Points L) :
    ρ.actVia (φ.comp u.symm.toAlgHom) (σ.pointsMap u.toAlgHom a) = ρ.actVia φ a := by
  have he : (φ.comp u.symm.toAlgHom).comp u.toAlgHom = φ := by
    ext x
    exact congrArg φ (u.symm_apply_apply x)
  unfold AlgebraicRepresentation.actVia
  simp only [MonoidHom.comp_apply, pointsMap_apply_apply, he]

include hc in
set_option maxHeartbeats 1300000 in
/-- Filtered Tate comparison for a rational frame compatible with an isomorphism
between the field of coordinates and the field of Tate scalars. -/
theorem AlgebraicRepresentation.isWeilNumber_of_filteredTateFrame_equiv
    [IsSimpleRing A] [FiniteDimensional ℚ A] [Infinite K] [FiniteDimensional K W]
    (ρ : (σ.baseChange K).AlgebraicRepresentation W) {w : ℤ}
    (hw : ρ.HasRationalScalarWeight w) (φ : L →ₐ[ℚ] S)
    (hφ : ∀ m, algebraMap S ℂ (φ (u.symm m)) = algebraMap M ℂ m)
    (a b : σ.Points L) {q d : ℕ} (hq : 1 < q) (hd : 0 < d)
    (hm : (Points.multiplier σ L a : L) = q)
    (hmb : Points.multiplier σ L b = 1) (hb : ρ.actVia φ b = 1)
    {T H : Module.End M V} {U : Module.End M Y} {e : Y →ₗ[M] V} {i : D →ₗ[M] Y}
    (hT : ∀ x, T (c x) = c (x * (a.val.1 : L ⊗[ℚ] A)))
    (hH : ∀ x, H (c x) = c (x * (b.val.1 : L ⊗[ℚ] A)))
    (hf : HasSquareZeroFiltration (T ^ d) (H - 1) U e i)
    (hu : HasSemiabelianWeights (q ^ d) (U.baseChange ℂ) (i.baseChange ℂ))
    (z : ℂ) (hz : HasEigenvalue ((ρ.actVia φ a).toLinearMap.baseChange ℂ) z) :
    Cohomology.Weights.IsWeilNumber q w z := by
  let f := σ.pointsMap u.toAlgHom
  let ψ := φ.comp u.symm.toAlgHom
  let E := localTateFrame u c hc
  let r : σ.Points M →* M ⊗[ℚ] A :=
    (Units.coeHom (M ⊗[ℚ] A)).comp (σ.baseChange M).underlyingUnit
  have hpow (n : ℕ) (x : M ⊗[ℚ] A) : (T ^ n) (E x) = E (x * r (f a ^ n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hr (y : M ⊗[ℚ] A) : T (E y) = E (y * r (f a)) := localTateFrame_right u c hc a T hT y
      rw [pow_succ' T n, mul_apply, ih, hr, pow_succ (f a), _root_.map_mul r, mul_assoc]
  have hma : (Points.multiplier σ M (f a ^ d) : M) = ↑(q ^ d) := by
    rw [map_pow, Units.val_pow_eq_pow_val]
    change (u (Points.multiplier σ L a : L)) ^ d = _
    rw [hm, map_natCast, Nat.cast_pow]
  have hmb' : Points.multiplier σ M (f b) = 1 := by
    rw [show f = σ.pointsMap u.toAlgHom from rfl, pointsMap_multiplier, hmb, _root_.map_one]
  rw [← actVia_fieldComparison u ρ φ a] at hz
  rw [← actVia_fieldComparison u ρ φ b] at hb
  exact ρ.isWeilNumber_of_filteredTateFrame_pow hw ψ hφ (f a) (f b) E hq hd hma hmb' hb
    (hpow d) (localTateFrame_right u c hc b H hH) hf hu z hz

end Langlands.Shimura.AlgebraInvolution
