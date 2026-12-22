import Langlands.Endoscopy.Weighted.FacetOrbitDepthAmbient
import Langlands.LinearAlgebra.WeightedValuationEigenvalue

/-! # The orbit depth bound from matrix coordinates of a chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj GeometricLie Classical

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {W : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F K

attribute [local instance] rootsFinite

/-- Matrix coordinates of the geometric Lie algebra of a chart, indexed by `n`.
Each index carries a weight in the character lattice and the weights span it.
The toral vector with coordinates `Y` becomes the diagonal matrix of the values
of `Y` on the weights; the root vector of `a` becomes a matrix with entries of
nonnegative valuation, supported where the weights differ by the root of `a`.
Each geometric point acts by conjugation by an invertible matrix. -/
structure Chart.MatrixRealization (M : Chart W P) (n : Type) [Fintype n] [DecidableEq n] where
  weight : n → D.X
  span : Submodule.span ℤ (Set.range weight) = ⊤
  map : Additive (lieKernel M.G K) →ₗ[K] Matrix n n K
  rootMatrix : W → Matrix n n K
  integral (a : W) (c c' : n) : 0 ≤ ord (rootMatrix a c c')
  support (a : W) (c c' : n) : rootMatrix a c c' ≠ 0 → weight c = weight c' + D.datum.root a
  expand (Y : ToralPoint D K) (z : W → K) :
    map (M.expand (Y, z)) = Matrix.diagonal (fun c => Y (weight c)) + ∑ a, z a • rootMatrix a
  conjugate (g : GeometricLie.Points K M.G) : ∃ Q : GL n K, ∀ x,
    map (adjoint M.G K g x) = (Q : Matrix n n K) * map x * ((Q⁻¹ : GL n K) : Matrix n n K)

namespace Chart.MatrixRealization

variable {M : Chart W P} {n : Type} [Fintype n] [DecidableEq n]

/-- In matrix coordinates, a vector satisfying the split depth bound has entries
of valuation at least `d + v (weight c') - v (weight c)`. -/
theorem entry_bound (ρ : M.MatrixRealization n) {v : ToralPoint D ℚ} {d : ℚ}
    {Y : Additive (lieKernel M.G K)} (hb : M.splitBound v d Y) (c c' : n) :
    ((d + ((v (ρ.weight c') : ℚ) : ℝ) - ((v (ρ.weight c) : ℚ) : ℝ) : ℝ) : WithTop ℝ) ≤
      ord (ρ.map Y c c') := by
  have hY : Y = M.expand ((M.expand.symm Y).1, (M.expand.symm Y).2) := by simp
  rw [hY, ρ.expand, Matrix.add_apply, Matrix.sum_apply]
  refine le_trans (le_min ?_ ?_) (AddValuation.map_add _ _ _)
  · rw [Matrix.diagonal_apply]
    split_ifs with hc
    · subst hc
      simpa using hb.1 (ρ.weight c)
    · simp
  · refine AddValuation.map_le_sum _ (fun a _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul, AddValuation.map_mul]
    by_cases ha : ρ.rootMatrix a c c' = 0
    · simp [ha]
    have hw := ρ.support a c c' ha
    have hreal : (d + ((v (ρ.weight c') : ℚ) : ℝ) - ((v (ρ.weight c) : ℚ) : ℝ) : ℝ) =
        ((rootDepth v d a : ℚ) : ℝ) := by
      rw [hw, map_add, rootDepth]
      push_cast
      ring
    rw [hreal, ← add_zero (((rootDepth v d a : ℚ) : ℝ) : WithTop ℝ)]
    exact add_le_add (hb.2 a) (ρ.integral a c c')

/-- A chart with matrix coordinates satisfies the orbit depth bound: every
eigenvalue of a conjugate of a toral vector satisfying the split depth bound has
valuation at least `d`, and these eigenvalues are the values on the weights. -/
theorem orbitDepth (ρ : M.MatrixRealization n) (v : ToralPoint D ℚ) (d : ℚ)
    (X : ToralPoint D K) (g : GeometricLie.Points K M.G)
    (hb : M.splitBound v d (adjoint M.G K g (M.expand (X, 0)))) (χ : D.X) :
    ((d : ℝ) : WithTop ℝ) ≤ ord (X χ) := by
  obtain ⟨Q, hQ⟩ := ρ.conjugate g
  have h0 : ρ.map (M.expand (X, 0)) = Matrix.diagonal (fun c => X (ρ.weight c)) := by
    rw [ρ.expand]
    simp
  refine WeightedValuationEigenvalue.le_of_span ord X ρ.weight ρ.span (fun c => ?_) χ
  let u : n → K := (Q : Matrix n n K).mulVec (Pi.single c 1)
  have hu : u ≠ 0 := by
    intro hu0
    have h1 : ((Q⁻¹ : GL n K) : Matrix n n K).mulVec u = Pi.single c 1 := by
      simp only [u, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    rw [hu0, Matrix.mulVec_zero] at h1
    have h2 := congrFun h1 c
    simp at h2
  have hev : (ρ.map (adjoint M.G K g (M.expand (X, 0)))).mulVec u = X (ρ.weight c) • u := by
    rw [hQ, h0]
    simp only [u, Matrix.mulVec_mulVec, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    rw [← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single, mul_one, ← Matrix.mulVec_smul]
    congr 1
    ext j
    by_cases hj : j = c
    · subst hj
      simp
    · simp [hj]
  exact WeightedValuationEigenvalue.le_eigenvalue ord _ (fun c => ((v (ρ.weight c) : ℚ) : ℝ))
    d (ρ.entry_bound hb) hu hev

end Chart.MatrixRealization

/-- Every chart built from words has matrix coordinates. -/
def MatrixRealizationStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
    {P : TameGrading B} {M : Chart W P} {w : Words W},
    M.FromWords w → ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n),
      Nonempty (M.MatrixRealization n)

/-- Matrix coordinates for every chart built from words give the orbit depth
bound for these charts. -/
theorem wordOrbitDepth_of_matrixRealization (h : MatrixRealizationStatement.{i,x,y,r,u}) :
    WordOrbitDepthStatement.{i,x,y,r,u} := by
  intro D W k _ _ F _ _ _ _ A B P M w N _ _ hM v d X g hb χ
  obtain ⟨n, _, _, ⟨ρ⟩⟩ := h hM
  exact ρ.orbitDepth v d X g hb χ

/-- Matrix coordinates for every chart built from words give the orbit depth
bound for every chart normalized by words. -/
theorem orbitDepth_of_matrixRealization (h : MatrixRealizationStatement.{i,x,y,r,u}) :
    OrbitDepthStatement.{i,x,y,r,u} :=
  orbitDepth_of_words (wordOrbitDepth_of_matrixRealization h)

end Langlands.Endoscopy.Weighted.Facet
