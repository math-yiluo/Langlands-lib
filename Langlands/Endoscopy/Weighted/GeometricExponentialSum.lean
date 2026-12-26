import Langlands.Endoscopy.Weighted.DiagramGeometricExpProof
import Mathlib.Topology.MetricSpace.Ultra.Pi
import Mathlib.Analysis.Matrix.Normed

/-! # Centralizers of products of small exponential points -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.DiagramExp
open GroupScheme GroupScheme.Lie GroupScheme.MatrixRepresentation CharZeroLocalField
open scoped GeometricLie

section Matrices
open scoped Matrix.Norms.Elementwise
private theorem cauchy {R : Type*} [Ring R] [UniformSpace R] [IsUniformAddGroup R]
    [NonarchimedeanRing R] [T2Space R] {f g : ℕ → R} {u v : R}
    (h : HasSum f u) (k : HasSum g v) :
    u * v = ∑' m : ℕ, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, f ij.1 * g ij.2 := by
  rw [← h.tsum_eq, ← k.tsum_eq]
  exact h.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal k.summable
    (h.summable.mul_of_nonarchimedean k.summable)

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K] {n p : ℕ}

set_option maxHeartbeats 900000 in
private theorem product_series {A B U V : Matrix (Fin n) (Fin n) K}
    (h : MatrixPair p A U) (k : MatrixPair p B V) (hc : Commute A B) :
    U * V = ∑' m : ℕ, (m.factorial : K)⁻¹ • (A + B) ^ m := by
  let : IsUltrametricDist (Matrix (Fin n) (Fin n) K) :=
    inferInstanceAs (IsUltrametricDist (Fin n → Fin n → K))
  have hn : NonarchimedeanAddGroup (Matrix (Fin n) (Fin n) K) :=
    IsUltrametricDist.nonarchimedeanAddGroup
  let : NonarchimedeanRing (Matrix (Fin n) (Fin n) K) :=
    { toIsTopologicalRing := inferInstance, is_nonarchimedean := hn.is_nonarchimedean }
  rw [cauchy h.1 k.1]
  refine tsum_congr fun m => ?_
  rw [hc.add_pow', Finset.smul_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← Nat.cast_smul_eq_nsmul K, smul_smul]
  congr 1
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hij, Nat.cast_add_choose]
  field_simp [Nat.factorial_ne_zero]

omit [IsUltrametricDist K] [CharZero K] in
private theorem tangent_commutes {A B V : Matrix (Fin n) (Fin n) K}
    (k : MatrixPair p B V) (h : Commute A V) : Commute A B := by
  have ha : Tendsto (fun _ : ℕ => A) atTop (𝓝 A) := tendsto_const_nhds
  refine tendsto_nhds_unique ((ha.mul k.2).congr' ?_) (k.2.mul ha)
  exact Eventually.of_forall fun m => ((h.pow_right _).sub_right (Commute.one_right A)).smul_right _

/-- The total tangent matrix suffices to test commutation with a product,
    provided its first term commutes with the second exponential. -/
theorem MatrixPair.product_commutes {A B U V g : Matrix (Fin n) (Fin n) K}
    (h : MatrixPair p A U) (k : MatrixPair p B V) (hv : Commute A V)
    (hg : Commute g (A + B)) : Commute g (U * V) := by
  rw [product_series h k (tangent_commutes k hv)]
  exact Commute.tsum_right _ fun m => (hg.pow_right m).smul_right _

end Matrices

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F Ω

private local instance sepNormed : NontriviallyNormedField Ω :=
  LocalGalois.Separable.sepClosureNormedField F

private local instance sepUltra : IsUltrametricDist Ω := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  exact IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm.mpr
    (isNonarchimedean_spectralNorm (K := F) (L := Ω))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private theorem matrix_commutes {g : G.affinePoints (CommAlgCat.of F (SeparableClosure F))}
    {X : Additive (lieKernel G (SeparableClosure F))} (hg : g • X = X)
    {n : ℕ} (ρ : MatrixRepresentation G (Fin n)) :
    Commute (ρ.affineMatrix (CommAlgCat.of F (SeparableClosure F)) g).val
      (ρ.kernelDifferential (SeparableClosure F) X) := by
  have he := kernelDifferential_adjoint ρ g X
  rw [hg] at he
  symm
  exact (congrArg (· * (ρ.affineMatrix _ g).val) he).trans (by rw [mul_assoc, Units.inv_mul, mul_one])

/-- A product of commuting exponentials is centralized by every point fixing
    the sum of their tangent vectors. No convergence assumption on the sum
    of the vectors is needed. -/
theorem product_commutes {X Y : Additive (lieKernel G (SeparableClosure F))}
    {u v g : G.affinePoints (CommAlgCat.of F (SeparableClosure F))}
    (h : DiagramExpPair G X u) (k : DiagramExpPair G Y v)
    (hv : v • X = X) (hg : g • (X + Y) = X + Y) : Commute g (u * v) := by
  apply point_ext
  intro n ρ
  have hd := matrix_commutes hg ρ
  rw [map_add] at hd
  simp only [map_mul, Units.val_mul]
  exact (((pair_iff _ _).mp h n ρ).product_commutes ((pair_iff _ _).mp k n ρ)
    (matrix_commutes hv ρ).symm hd).eq

variable (E : DiagramExponential G) (X Y : Additive (lieKernel G (SeparableClosure F)))

/-- Remove the exponential of the `Y` component of `X` using the exponential
    of its negative. Both domain conditions are imposed in the lemmas below. -/
def residual := E.exp X * E.exp (-Y)

theorem stabilizes {x : Additive (lieKernel G (SeparableClosure F))} (h : x ∈ E.domain) :
    E.exp x • x = x := by
  apply E.injective (E.stable _ _ h) h
  rw [E.conjugate _ _ h, mul_inv_cancel_right]

theorem stabilizes_neg (h : -Y ∈ E.domain) : E.exp (-Y) • Y = Y := by
  have he := stabilizes E h
  change adjoint G (SeparableClosure F) _ (-Y) = -Y at he
  rw [map_neg, neg_inj] at he
  exact he

theorem residual_commutes (h : X ∈ E.domain) (k : -Y ∈ E.domain)
    (hv : E.exp (-Y) • (X - Y) = X - Y) (g : G.affinePoints (CommAlgCat.of F (SeparableClosure F)))
    (hg : g • (X - Y) = X - Y) : Commute (residual E X Y) g := by
  have he : E.exp (-Y) • X = X := by
    change adjoint G (SeparableClosure F) (E.exp (-Y)) (X - Y) = X - Y at hv
    have hy : adjoint G (SeparableClosure F) (E.exp (-Y)) Y = Y := stabilizes_neg E Y k
    rw [map_sub, hy, sub_left_inj] at hv
    exact hv
  exact (product_commutes ((E.graph _ _).mpr ⟨h, rfl⟩) ((E.graph _ _).mpr ⟨k, rfl⟩)
    he (by rw [← sub_eq_add_neg]; exact hg)).symm

theorem factorization (h : X ∈ E.domain) (k : -Y ∈ E.domain)
    (hv : E.exp (-Y) • (X - Y) = X - Y) :
    E.exp X = (E.exp (-Y))⁻¹ * residual E X Y := by
  rw [← (residual_commutes E X Y h k hv _ hv).inv_right.eq, residual, mul_inv_cancel_right]

end Langlands.Endoscopy.Weighted.DiagramExp
