import Langlands.Shimura.Coefficients.AlgebraicPointScalarExtension
import Langlands.Shimura.Unitary.PointsSplit

/-! # Traces of algebraic representations at geometrically matching points -/
noncomputable section
open scoped TensorProduct
set_option autoImplicit false
namespace Langlands.Shimura.AlgebraInvolution

variable {A : Type} [Ring A] [Algebra ℚ A] {σ : AlgebraInvolution ℚ A}
  {K : Type} [Field K] [Algebra ℚ K] {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (σ.baseChange K).AlgebraicRepresentation W)
  {S : Type} [Field S] [Algebra ℚ S] [Algebra K S]
  {L : Type} [Field L] [Algebra ℚ L]

/-- The character evaluated on points via the coefficient tower. -/
def AlgebraicRepresentation.pointTrace (x : σ.Points S) : S :=
  LinearMap.trace S (S ⊗[K] W) (ρ.act S (σ.towerPoints K S x)).toLinearMap

theorem AlgebraicRepresentation.pointTrace_conj {x y : σ.Points S} (h : IsConj x y) :
    ρ.pointTrace x = ρ.pointTrace y := by
  let r : σ.Points S →* Module.End S (S ⊗[K] W) :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ((ρ.act S).comp (σ.towerPoints K S))
  obtain ⟨k, hk⟩ := r.map_isConj h
  have he : r y = ↑k * r x * ↑k⁻¹ := by
    change ↑k * r x = r y * ↑k at hk
    rw [hk, Units.mul_inv_cancel_right]
  change LinearMap.trace S _ (r x) = LinearMap.trace S _ (r y)
  rw [he, LinearMap.trace_conj]

variable [Module.Finite K W] {T : Type} [Field T] [Algebra K T] [Algebra ℚ T]
    [Algebra S T] [IsScalarTower ℚ S T] [IsScalarTower K S T]

/-- Traces commute with scalar extension along the coefficient tower. -/
theorem AlgebraicRepresentation.pointTrace_map (x : σ.Points S) :
    algebraMap S T (ρ.pointTrace x) = ρ.pointTrace (σ.pointsMap (IsScalarTower.toAlgHom ℚ S T) x) := by
  let g := σ.towerPoints K S x
  let e := ρ.actBaseChangeIntertwiner (T := T) g
  let P := (ρ.act S g).toLinearMap.baseChange T
  have h : e.val.conj P = (ρ.act T (σ.towerPoints K T
      (σ.pointsMap (IsScalarTower.toAlgHom ℚ S T) x))).toLinearMap := by
    rw [← pointsMap_towerPoints σ K (IsScalarTower.toAlgHom K S T) _ (fun _ => rfl)]
    apply LinearMap.ext
    intro y
    change e.val (P (e.val.symm y)) = _
    rw [show e.val (P (e.val.symm y)) = _ from e.property _, e.val.apply_symm_apply]
    rfl
  unfold pointTrace
  rw [← LinearMap.trace_baseChange, ← h, LinearMap.trace_conj']

/-- A diagonal point stably conjugate to the local element computes the
trace after embedding the local coefficient field in the target field. -/
theorem AlgebraicRepresentation.trace_actVia_matching [IsAlgClosed T]
    (φ : L →ₐ[ℚ] S) (x : σ.Points L) (γ : σ.similitudes)
    (h : IsConj (σ.diagonalPoints (AlgebraicClosure L) γ)
      (σ.pointsMap (IsScalarTower.toAlgHom ℚ L (AlgebraicClosure L)) x)) :
    algebraMap S T (LinearMap.trace S (S ⊗[K] W) (ρ.actVia φ x).toLinearMap) =
      ρ.pointTrace (σ.diagonalPoints T γ) := by
  let ψ := (IsScalarTower.toAlgHom ℚ S T).comp φ
  let : Algebra L T := ψ.toRingHom.toAlgebra
  let u : AlgebraicClosure L →ₐ[L] T := IsAlgClosed.lift
  have hu : u.toRingHom.toRatAlgHom.comp (IsScalarTower.toAlgHom ℚ L (AlgebraicClosure L)) = ψ := by
    ext z
    exact u.commutes z
  have hc := (σ.pointsMap u.toRingHom.toRatAlgHom).map_isConj h
  rw [pointsMap_diagonalPoints, pointsMap_apply_apply, hu] at hc
  change algebraMap S T (ρ.pointTrace (σ.pointsMap φ x)) = _
  rw [pointTrace_map, pointsMap_apply_apply]
  exact ρ.pointTrace_conj hc.symm

omit [Module.Finite K W] in
/-- Stable conjugacy of rational entries gives the same character. -/
theorem AlgebraicRepresentation.pointTrace_stable [IsAlgClosed T] {γ δ : σ.similitudes}
    (h : IsConj (σ.diagonalPoints (AlgebraicClosure ℚ) γ) (σ.diagonalPoints (AlgebraicClosure ℚ) δ)) :
    ρ.pointTrace (σ.diagonalPoints T γ) = ρ.pointTrace (σ.diagonalPoints T δ) := by
  let u : AlgebraicClosure ℚ →ₐ[ℚ] T := IsAlgClosed.lift
  have hc := (σ.pointsMap u).map_isConj h
  rw [pointsMap_diagonalPoints, pointsMap_diagonalPoints] at hc
  exact ρ.pointTrace_conj hc

end Langlands.Shimura.AlgebraInvolution
