import Langlands.Stabilization.Geometric.Descent.JordanPart
import Langlands.GroupScheme.JordanComponentsProof
import Langlands.GroupScheme.Reductive.SelfAdjointRealizationProof
import Langlands.GroupScheme.Rational.GeometricPointHom

/-! # Recognizing semisimple points by geometric tori -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

open GroupScheme GroupScheme.GaloisPointComparison GroupScheme.JordanComponents
open Langlands.AlgebraicGeometry.PointTopology

section ClosedEmbedding

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- An invertible semisimple matrix admits an exponential interpolation of
its powers independent of the polynomial variable. -/
private theorem powers {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (hu : IsUnit M) (hs : Module.End.IsSemisimple M.toLin') :
    ∃ Φ : Matrix (Fin n) (Fin n) (ExpPolyAlgebra K), IsUnit Φ ∧
      ∀ (a : ℕ) (b : K), (expEval K a b).mapMatrix Φ = M ^ a := by
  classical
  obtain ⟨Λ, hev⟩ := exists_finset_units_eigenvalues hu
  have hΛ : ∀ q : K[X], (∀ w ∈ Λ, q.eval (w : K) = 0) → aeval M q = 0 := by
    intro q hq
    refine aeval_eq_zero_of_isSemisimple hs fun z hz => ?_
    obtain ⟨w, hw, rfl⟩ := hev z hz
    exact hq w hw
  let A := ExpPolyAlgebra K
  let Φ := spectralSum M Λ A fun w => MonoidAlgebra.single w 1
  let Ψ := spectralSum M Λ A fun w => MonoidAlgebra.single w⁻¹ 1
  have he : Φ * Ψ = 1 := by
    rw [spectralSum_mul hΛ, ← spectralSum_one hΛ A]
    congr 1
    funext w
    rw [Pi.mul_apply, MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one]
    rfl
  refine ⟨Φ, ⟨⟨Φ, Ψ, he, mul_eq_one_comm.1 he⟩, rfl⟩, fun a b => ?_⟩
  rw [map_spectralSum, ← spectralSum_pow hΛ a]
  congr 1
  funext w
  simp

variable [CharZero K] {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffine H.X.left]

theorem semisimple_of_closed_matrix {n : ℕ} (ρ : MatrixRepresentation H (Fin n))
    (hρ : IsClosedSubgroup ρ) (x : rationalPoints H)
    (hs : Module.End.IsSemisimple (Matrix.toLin' (ρ.rationalMatrix x : Matrix (Fin n) (Fin n) K))) :
    SemisimplePoint.IsSemisimple x := by
  let := hρ.mono_overHom
  obtain ⟨Φ, hu, he⟩ := powers _ (Units.isUnit (ρ.rationalMatrix x)) hs
  obtain ⟨y, hy⟩ := exists_expPoly_point ρ hρ x Φ hu (fun a => he a a)
  have hpow (a : ℕ) : specialize (expEval K a 0) y = x ^ a := by
    apply ρ.rationalMatrix_injective
    apply Units.ext
    rw [rationalMatrix_specialize, hy, he, map_pow, Units.val_pow_eq_pow_val]
  intro m σ
  refine isSemisimple_of_expEval_pow
    (σ.affineMatrix (CommAlgCat.of K (ExpPolyAlgebra K)) y :
      Matrix (Fin m) (Fin m) (ExpPolyAlgebra K)) _ fun a => ?_
  rw [← rationalMatrix_specialize, hpow, map_pow, Units.val_pow_eq_pow_val]

end ClosedEmbedding

namespace Component

variable {F : Type u} [Field F] [CharZero F] (C : Component F)

/-- Membership after extension to the algebraic closure in a closed torus. -/
def InGeometricTorus (x : C.points) : Prop :=
  ∃ (T : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure F))))
    (j : T.toGrp ⟶ baseChanged F (AlgebraicClosure F) C.G),
      IsTorus T.toGrp ∧ IsClosedSubgroup j ∧
        geometricRationalPointHom (K := AlgebraicClosure F) C.G x ∈ (rationalPoints.map j).range

theorem inGeometricTorus_of_semisimple {x : C.points} (hx : C.Semisimple x) :
    C.InGeometricTorus x := by
  let K := AlgebraicClosure F
  let H := baseChanged F K C.G
  have hH : IsConnectedReductive H := connectedReductiveFieldExtensionStatement F K C.G C.reductive
  let := hH.smooth
  let := hH.connectedSpace
  let := hH.isAffineHom
  let := isAffine_of_isAffineHom H.X.hom
  let y := geometricRationalPointHom (K := K) C.G x
  have hy : SemisimplePoint.IsSemisimple y := by
    let := C.reductive.smooth
    obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement F C.G C.reductive.isAffineHom inferInstance
    apply semisimple_of_closed_matrix _ (ρ.isClosedSubgroup_baseChange (baseMap F K) hρ)
    unfold y
    rw [geometricRationalPointHom_apply, MatrixRepresentation.rationalMatrix_baseChange_geometricRationalPoint]
    exact hx n ρ
  obtain ⟨T, j, t, hj, ht⟩ := semisimplePointMaximalTorus K H y hy
  exact ⟨T, j, hj.1, hj.2.1, t, ht⟩

theorem semisimple_of_inGeometricTorus {x : C.points} (hx : C.InGeometricTorus x) :
    C.Semisimple x := by
  obtain ⟨T, j, hT, _, t, ht⟩ := hx
  let K := AlgebraicClosure F
  let := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  let := isAffine_of_isAffineHom T.toGrp.X.hom
  have hss : SemisimplePoint.IsSemisimple t := by
    intro n ρ
    let f : CommAlgCat.of K K ⟶ CommAlgCat.of K (AlgebraicClosure K) :=
      CommAlgCat.ofHom (Algebra.ofId _ _)
    have h := SemisimplePoints.isSemisimple_of_isMultiplicativeType T.toGrp
      hT.isMultiplicativeType ρ ((algSpec _).map f.op ≫ rationalPointEquiv K T.toGrp.X t)
    rw [MatrixRepresentation.affineMatrix_naturality, ← rationalMatrix_eq_affineMatrix] at h
    let M := (ρ.rationalMatrix t : Matrix (Fin n) (Fin n) K)
    let e := Lie.coordinateTensorEquiv (k := K) (K := AlgebraicClosure K) n
    have he : Module.End.IsSemisimple (M.toLin'.baseChange (AlgebraicClosure K)) ↔
        Lie.IsGeometricallySemisimpleMatrix M :=
      e.isSemisimple_iff _ _ (LinearMap.ext fun v => Lie.coordinateTensorEquiv_baseChange M v)
    exact Algebra.isSemisimple_of_baseChange M.toLin' (he.mpr h)
  have hy := SemisimplePoint.map hss j
  rw [ht, geometricRationalPointHom_apply] at hy
  intro n ρ
  have h := hy n (ρ.baseChange (baseMap F K))
  rw [MatrixRepresentation.rationalMatrix_baseChange_geometricRationalPoint] at h
  exact h

theorem semisimple_iff_inGeometricTorus (x : C.points) :
    C.Semisimple x ↔ C.InGeometricTorus x :=
  ⟨C.inGeometricTorus_of_semisimple, C.semisimple_of_inGeometricTorus⟩

end Component

end Langlands.Stabilization.Geometric
