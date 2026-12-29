import Langlands.Endoscopy.Weighted.FacetWeightedMatrixReduction
import Langlands.Endoscopy.Weighted.FacetOrbitDepthMatrix
import Langlands.Endoscopy.Weighted.FacetSplitMatrixContraction
import Langlands.Endoscopy.Weighted.FacetNilpotentLeading

/-! # Instability from common integral matrices for the word vectors -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GeometricLie Classical Matrix

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "κ" => AlgebraicClosure k
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k κ)) G

attribute [local instance] Facet.splitAffineBaseChange

attribute [local instance] rootsFinite

/-- Matching matrix models for word vectors have identical weights and use the
same integer matrices on the two sides. Only the residual differential needs
to be injective. -/
def MatchedWordMatricesStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
    {P : TameGrading B} {M : Chart W P} {S : SplitChart W k} {w : Words W} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    M.FromWords w → S.FromWords w →
    ∃ (n : ℕ) (ρ : M.MatrixRealization (Fin n))
      (τ : MatrixRepresentation ((GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj
        S.G) (Fin n)) (U : W → Matrix (Fin n) (Fin n) ℤ),
      Function.Injective (τ.kernelDifferential (AlgebraicClosure k)) ∧
      (∀ a, ρ.rootMatrix a = (U a).map (Int.castRingHom (SeparableClosure F))) ∧
      ∀ (Y : ToralPoint D (AlgebraicClosure k)) (z : W → AlgebraicClosure k),
        τ.kernelDifferential (AlgebraicClosure k)
          ((Lie.kernelBaseChangeLinearEquiv k (AlgebraicClosure k) S.G (AlgebraicClosure k)).symm
            (S.expand (Y, z))) = Matrix.diagonal (fun c => Y (ρ.weight c)) +
              ∑ a, z a • (U a).map (Int.castRingHom (AlgebraicClosure k))

variable {M : Chart W P} {C : Chart R P} {n : ℕ}

/-- Integer root matrices respect weighted reduction, including when the chart
is restricted to a smaller root system. -/
theorem Chart.MatrixRealization.graded (ρ : M.MatrixRealization (Fin n))
    (U : W → Matrix (Fin n) (Fin n) ℤ)
    (hU : ∀ a, ρ.rootMatrix a = (U a).map (Int.castRingHom K))
    (h : R ⊆ W) (v : ToralPoint D ℚ) (d : ℚ) (f : C.Coordinates) (y : f.lattice v d) :
    GradedMatrix P (fun c => v (ρ.weight c)) d
      (ρ.map (M.expand (B.geometricPoint (f.coords y.val).1,
        insertRoots h (fun a => ((f.coords y.val).2 a).val))))
      (Matrix.diagonal (fun c => (f.leading v d y).1 (ρ.weight c)) +
        ∑ a, insertRoots h (f.leading v d y).2 a • (U a).map (Int.castRingHom κ)) := by
  rw [ρ.expand]
  refine GradedMatrix.add (GradedMatrix.diagonal fun c => ?_) (GradedMatrix.sum fun a => ?_)
  · exact ⟨f.toralPiece v d y (ρ.weight c), rfl, rfl⟩
  intro i j
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  have hentry : GradedEntry P 0 (ρ.rootMatrix a i j) ((U a).map (Int.castRingHom κ) i j) := by
    rw [hU]
    exact GradedEntry.intCast P (U a i j)
  by_cases he : ρ.rootMatrix a i j = 0
  · rw [he] at hentry
    rw [he, hentry.zero_of_left, mul_zero, mul_zero]
    exact GradedEntry.zero P _
  by_cases ha : a.val ∈ R
  · simp only [insertRoots, dite_eq_left ha]
    let b : R := ⟨a.val, ha⟩
    have hc : GradedEntry P (rootDepth v d b) ((f.coords y.val).2 b).val
        ((f.leading v d y).2 b) := ⟨⟨_, y.property.2 b⟩, rfl, rfl⟩
    apply hc.mul hentry
    rw [ρ.support a i j he, map_add]
    unfold rootDepth
    change d - v (D.datum.root a) + 0 = _
    ring
  simp only [insertRoots, dite_eq_right ha, zero_mul]
  exact GradedEntry.zero P _

/-- Conjugacy gives strictly deeper eigenvalues. Weighted reduction then gives
a nilpotent matrix and hence a contraction in the restricted split chart. -/
theorem residualLeadingInstability_of_matchedWordMatrices
    (hm : MatchedWordMatricesStatement.{i,x,y,r,u}) :
    ResidualLeadingInstabilityStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N hg hr hw _ _ _ f S hs d X hX y hy
  obtain ⟨M, h, j, hM, hj⟩ := hw
  obtain ⟨L, h', j', hL, hj'⟩ := hs
  obtain ⟨n, ρ, τ, U, hinj, hU, hex⟩ := hm hg hr hM hL
  apply hj'.contraction_of_nilpotent hg hr τ hinj (f.leading v d y).1 (f.leading v d y).2
  rw [hex]
  have he : h' = h := Subsingleton.elim _ _
  subst h'
  obtain ⟨g, hg⟩ := hy
  obtain ⟨Q, hQ⟩ := ρ.conjugate (g ≫ j.hom.hom)
  refine (ρ.graded U hU h v d f y).isNilpotent Q (fun c => X (ρ.weight c)) (fun c => hX _) ?_
  rw [← hj.expand, f.spec, ← hg, SplitExistence.targetMapLinear_adjoint, hj.expand]
  have hzero : insertRoots h (0 : R → SeparableClosure F) = 0 := by
    funext a
    simp [insertRoots]
  rw [hzero, hQ, ρ.expand]
  simp
  rfl

end Langlands.Endoscopy.Weighted.Facet
