import Langlands.Representation.RealReductive.ParabolicLeviCartanDiagonal
import Langlands.Representation.RealReductive.DiagonalSubgroupCoordinates
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Diagonal coordinates of a complex Levi Cartan centralizer
-/

noncomputable section

open scoped TensorProduct
open Langlands.LinearLieGroup Langlands.ComplexUnitZariskiClosure MvPolynomial

open private instNormedRingTensorProductRealComplex_langlands
  instNormedAlgebraComplexTensorProductReal_langlands
  from Langlands.Representation.RealReductive.InnerTypeConnectedProof

namespace Langlands.RealReductive.ParabolicPair

open private locus_complexLeviCartanCentralizer
  from Langlands.Representation.RealReductive.ParabolicLeviCartanConnected

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R)

local notation "B" => ℂ ⊗[ℝ] A
local notation "M₀" => P.zeroLevi.identityComponent
local notation "ι" => Fin (Module.finrank ℂ B)

private theorem leftMulMatrix_eq_diagonal {T : LieSubalgebra ℝ (M₀).lieAlgebra}
    (hR : R.IsConnectedRealPoints) (hT : (M₀).IsCompactCartan T)
    (x : P.complexLeviCartanCentralizer T) :
    Algebra.leftMulMatrix (P.complexLeviCartanBasis hT) ((x : Bˣ) : B) =
      Matrix.diagonal (fun i => Algebra.leftMulMatrix (P.complexLeviCartanBasis hT)
        ((x : Bˣ) : B) i i) := by
  obtain ⟨p, hp⟩ := P.exists_diagonal_complexLeviCartanBasis hR hT x.property
  rw [hp]
  simp

private theorem isUnit_leftMulMatrix_entry {T : LieSubalgebra ℝ (M₀).lieAlgebra}
    (hR : R.IsConnectedRealPoints) (hT : (M₀).IsCompactCartan T)
    (x : P.complexLeviCartanCentralizer T) (i : ι) :
    IsUnit (Algebra.leftMulMatrix (P.complexLeviCartanBasis hT) ((x : Bˣ) : B) i i) := by
  let f := Algebra.leftMulMatrix (P.complexLeviCartanBasis hT)
  have hu : IsUnit (f ((x : Bˣ) : B)) := (x : Bˣ).isUnit.map f
  change IsUnit (Algebra.leftMulMatrix (P.complexLeviCartanBasis hT) ((x : Bˣ) : B)) at hu
  rw [P.leftMulMatrix_eq_diagonal hR hT x, Matrix.isUnit_diagonal] at hu
  exact hu.map (Pi.evalRingHom (fun _ : ι => ℂ) i)

/-- The diagonal regular representation of the Cartan centralizer. -/
def complexLeviCartanDiagonalHom {T : LieSubalgebra ℝ (M₀).lieAlgebra}
    (hR : R.IsConnectedRealPoints) (hT : (M₀).IsCompactCartan T) :
    P.complexLeviCartanCentralizer T →* (ι → ℂˣ) where
  toFun x i := Units.mk0 _ (P.isUnit_leftMulMatrix_entry hR hT x i).ne_zero
  map_one' := by
    let f := Algebra.leftMulMatrix (P.complexLeviCartanBasis hT)
    funext i
    apply Units.ext
    change f (1 : B) i i = 1
    rw [map_one, Matrix.one_apply_eq]
  map_mul' x y := by
    funext i
    apply Units.ext
    change Algebra.leftMulMatrix (P.complexLeviCartanBasis hT)
        (((x : Bˣ) : B) * ((y : Bˣ) : B)) i i =
      Algebra.leftMulMatrix (P.complexLeviCartanBasis hT) ((x : Bˣ) : B) i i *
        Algebra.leftMulMatrix (P.complexLeviCartanBasis hT) ((y : Bˣ) : B) i i
    rw [map_mul, P.leftMulMatrix_eq_diagonal hR hT x, P.leftMulMatrix_eq_diagonal hR hT y,
      Matrix.diagonal_mul_diagonal]
    simp

theorem complexLeviCartanDiagonalHom_val {T : LieSubalgebra ℝ (M₀).lieAlgebra}
    (hR : R.IsConnectedRealPoints) (hT : (M₀).IsCompactCartan T)
    (x : P.complexLeviCartanCentralizer T) (i : ι) :
    (P.complexLeviCartanDiagonalHom hR hT x i : ℂ) =
      Algebra.leftMulMatrix (P.complexLeviCartanBasis hT) ((x : Bˣ) : B) i i :=
  rfl

theorem complexLeviCartanDiagonalHom_injective {T : LieSubalgebra ℝ (M₀).lieAlgebra}
    (hR : R.IsConnectedRealPoints) (hT : (M₀).IsCompactCartan T) :
    Function.Injective (P.complexLeviCartanDiagonalHom hR hT) := by
  intro x y h
  apply Subtype.ext
  apply Units.ext
  apply Algebra.leftMulMatrix_injective (P.complexLeviCartanBasis hT)
  rw [P.leftMulMatrix_eq_diagonal hR hT x, P.leftMulMatrix_eq_diagonal hR hT y]
  exact congrArg (fun z : ι → ℂˣ => Matrix.diagonal fun i => (z i : ℂ)) h

attribute [local instance] instNormedRingTensorProductRealComplex_langlands
  instNormedAlgebraComplexTensorProductReal_langlands

theorem continuous_complexLeviCartanDiagonalHom {T : LieSubalgebra ℝ (M₀).lieAlgebra}
    (hR : R.IsConnectedRealPoints) (hT : (M₀).IsCompactCartan T) :
    Continuous (P.complexLeviCartanDiagonalHom hR hT) := by
  apply continuous_pi
  intro i
  apply Units.isEmbedding_val₀.continuous_iff.mpr
  let l := Matrix.entryLinearMap ℂ ℂ i i ∘ₗ
    (Algebra.leftMulMatrix (P.complexLeviCartanBasis hT)).toLinearMap
  exact l.continuous_of_finiteDimensional.comp (Units.continuous_val.comp continuous_subtype_val)

section

variable {S n : Type*} [Ring S] [Algebra ℂ S] [Fintype n] [DecidableEq n]

private theorem toLinAlgEquiv_leftMulMatrix (b : Module.Basis n ℂ S) (x y : S) :
    Matrix.toLinAlgEquiv b (Algebra.leftMulMatrix b x) y = x * y := by
  change Matrix.toLinAlgEquiv b (LinearMap.toMatrixAlgEquiv b (Algebra.lmul ℂ S x)) y = _
  rw [Matrix.toLinAlgEquiv_toMatrixAlgEquiv]
  rfl

private theorem isUnit_of_isUnit_leftMulMatrix (b : Module.Basis n ℂ S)
    (x : S) (hx : IsUnit (Algebra.leftMulMatrix b x)) : IsUnit x := by
  obtain ⟨m, hm⟩ := hx
  let L := Matrix.toLinAlgEquiv b (↑(m⁻¹) : Matrix n n ℂ)
  have hleft (y : S) : L (x * y) = y := by
    rw [← toLinAlgEquiv_leftMulMatrix b x y]
    change (L ∘ₗ Matrix.toLinAlgEquiv b (Algebra.leftMulMatrix b x)) y = y
    dsimp only [L]
    rw [← Matrix.toLinAlgEquiv_mul, ← hm, Units.inv_mul, Matrix.toLinAlgEquiv_one,
      LinearMap.id_apply]
  have hright : x * L 1 = 1 := by
    rw [← toLinAlgEquiv_leftMulMatrix b]
    change (Matrix.toLinAlgEquiv b (Algebra.leftMulMatrix b x) ∘ₗ L) 1 = 1
    dsimp only [L]
    rw [← Matrix.toLinAlgEquiv_mul, ← hm, Units.mul_inv, Matrix.toLinAlgEquiv_one,
      LinearMap.id_apply]
  refine ⟨⟨x, L 1, hright, ?_⟩, rfl⟩
  apply (show Function.LeftInverse L (fun y : S => x * y) from hleft).injective
  change x * (L 1 * x) = x * 1
  rw [← mul_assoc, hright, one_mul, mul_one]

end

private def diagonalLift (b : Module.Basis ι ℂ B) : (ι → ℂ) →ₗ[ℂ] B :=
  LinearMap.applyₗ (R := ℂ) (1 : B) ∘ₗ
    (Matrix.toLinAlgEquiv b).toLinearMap ∘ₗ Matrix.diagonalLinearMap ι ℂ ℂ

private theorem diagonalLift_eq {T : LieSubalgebra ℝ (M₀).lieAlgebra}
    (hR : R.IsConnectedRealPoints) (hT : (M₀).IsCompactCartan T)
    (x : P.complexLeviCartanCentralizer T) :
    diagonalLift (P.complexLeviCartanBasis hT)
      (fun i => (P.complexLeviCartanDiagonalHom hR hT x i : ℂ)) = ((x : Bˣ) : B) := by
  change Matrix.toLinAlgEquiv (P.complexLeviCartanBasis hT)
    (Matrix.diagonal (fun i =>
      Algebra.leftMulMatrix (P.complexLeviCartanBasis hT) ((x : Bˣ) : B) i i)) 1 = _
  rw [← P.leftMulMatrix_eq_diagonal hR hT x, toLinAlgEquiv_leftMulMatrix, mul_one]

set_option maxHeartbeats 600000 in
private theorem mem_complexLeviCartanDiagonalHom_range_of_polynomials
    {T : LieSubalgebra ℝ (M₀).lieAlgebra} (hR : R.IsConnectedRealPoints)
    (hT : (M₀).IsCompactCartan T) (z : ι → ℂˣ)
    (hz : ∀ p : MvPolynomial ι ℂ,
      (∀ x ∈ (P.complexLeviCartanDiagonalHom hR hT).range,
        MvPolynomial.eval (fun i => (x i : ℂ)) p = 0) →
        MvPolynomial.eval (fun i => (z i : ℂ)) p = 0) :
    z ∈ (P.complexLeviCartanDiagonalHom hR hT).range := by
  let D := P.complexLeviCartanDiagonalHom hR hT
  let f := Algebra.leftMulMatrix (P.complexLeviCartanBasis hT)
  let β := Pi.basisFun ℂ ι
  have hlinear (l : (ι → ℂ) →ₗ[ℂ] ℂ) (w : ι → ℂˣ) :
      aeval (fun i => (w i : ℂ)) (linearPolynomial β l) = l (fun i => (w i : ℂ)) := by
    simpa only [β, Pi.basisFun_equivFun, LinearEquiv.refl_apply] using
      eval_linearPolynomial β l (fun i => (w i : ℂ))
  let ψ := diagonalLift (P.complexLeviCartanBasis hT)
  let w : ι → ℂ := fun i => z i
  have hm : f (ψ w) = Matrix.diagonal w := by
    ext i j
    let l := Matrix.entryLinearMap ℂ ℂ i j ∘ₗ
      (f.toLinearMap ∘ₗ ψ - Matrix.diagonalLinearMap ι ℂ ℂ)
    have he := hz (linearPolynomial β l) (by
      rintro s ⟨x, rfl⟩
      rw [← aeval_eq_eval, hlinear]
      change f (ψ (fun i => (D x i : ℂ))) i j -
        Matrix.diagonal (fun i => (D x i : ℂ)) i j = 0
      rw [P.diagonalLift_eq hR hT]
      exact sub_eq_zero.mpr (congrArg (fun m : Matrix ι ι ℂ => m i j)
        (P.leftMulMatrix_eq_diagonal hR hT x)))
    rw [← aeval_eq_eval, hlinear] at he
    exact sub_eq_zero.mp he
  have hu : IsUnit (f (ψ w)) := by
    rw [hm, Matrix.isUnit_diagonal, Pi.isUnit_iff]
    exact fun i => (z i).isUnit
  obtain ⟨x, hx⟩ := isUnit_of_isUnit_leftMulMatrix _ _ hu
  let b₀ := Module.Basis.baseChange ℂ (Module.finBasis ℝ A)
  have hxH : x ∈ P.complexLeviCartanCentralizer T := by
    change x ∈ (P.complexLeviCartanCentralizer T : Set Bˣ)
    rw [← locus_complexLeviCartanCentralizer P T]
    intro p hp
    let q := bind₁ (fun i => linearPolynomial β (b₀.coord i ∘ₗ ψ)) p
    have hq (s : ι → ℂˣ) : aeval (fun i => (s i : ℂ)) q =
        aeval (b₀.equivFun (ψ (fun i => (s i : ℂ)))) p := by
      dsimp only [q]
      rw [aeval_bind₁]
      congr 2
      funext i
      rw [hlinear]
      rfl
    have hzero := hz q (by
      rintro s ⟨y, rfl⟩
      rw [← aeval_eq_eval, hq, P.diagonalLift_eq hR hT]
      exact (mem_vanishing b₀).1 hp y y.property)
    rw [← aeval_eq_eval, hq, ← hx] at hzero
    exact hzero
  refine ⟨⟨x, hxH⟩, ?_⟩
  funext i
  apply Units.ext
  change f (x : B) i i = w i
  rw [hx, hm, Matrix.diagonal_apply_eq]

/-- The complex Levi Cartan centralizer has monomial coordinates with a monomial inverse
in the entries of its diagonal regular representation. -/
theorem exists_complexLeviCartanCoordinates {T : LieSubalgebra ℝ (M₀).lieAlgebra}
    (hR : R.IsConnectedRealPoints) (hT : (M₀).IsCompactCartan T) :
    ∃ (r : ℕ) (C : (Fin r → ℂˣ) ≃* (P.complexLeviCartanCentralizer T)) (lift : Fin r → (ι → ℤ))
      (weights : ι → Fin r → ℤ),
      (∀ (t : Fin r → ℂˣ) i, dualTorusEvaluation (P.complexLeviCartanDiagonalHom hR hT (C t))
        (Multiplicative.ofAdd (lift i)) = t i) ∧
      ∀ t i, P.complexLeviCartanDiagonalHom hR hT (C t) i =
        dualTorusEvaluation t (Multiplicative.ofAdd (weights i)) := by
  let D := P.complexLeviCartanDiagonalHom hR hT
  let : ConnectedSpace (P.complexLeviCartanCentralizer T) :=
    P.connectedSpace_complexLeviCartanCentralizer hT
  have hpre : IsPreconnected (D.range : Set (ι → ℂˣ)) :=
    isPreconnected_range (P.continuous_complexLeviCartanDiagonalHom hR hT)
  obtain ⟨r, F, lift, weights, hF, hrange, hlift, hweights⟩ :=
    exists_diagonalSubgroupCoordinates D.range hpre
      (mem_iff_diagonalRelations (P.mem_complexLeviCartanDiagonalHom_range_of_polynomials hR hT))
  let F' : (Fin r → ℂˣ) →* D.range :=
    F.codRestrict _ (fun t => hrange ▸ (show F t ∈ F.range from ⟨t, rfl⟩))
  have hbij : Function.Bijective F' := by
    refine ⟨fun _ _ h => hF (congrArg Subtype.val h), ?_⟩
    intro x
    obtain ⟨t, ht⟩ : (x : ι → ℂˣ) ∈ F.range := hrange.symm ▸ x.property
    exact ⟨t, Subtype.ext ht⟩
  let E := MonoidHom.ofInjective (P.complexLeviCartanDiagonalHom_injective hR hT)
  let C := (MulEquiv.ofBijective F' hbij).trans E.symm
  have hC (t : Fin r → ℂˣ) : D (C t) = F t :=
    congrArg Subtype.val (E.apply_symm_apply (F' t))
  exact ⟨r, C, lift, weights, fun t i => hC t ▸ hlift t i, fun t i => hC t ▸ hweights t i⟩

end Langlands.RealReductive.ParabolicPair
