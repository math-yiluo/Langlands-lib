import Langlands.Stabilization.Geometric.Descent.SL2Pair.Discriminant
import Langlands.GroupScheme.Lie.SpecialLinearRootColumn
import Langlands.Endoscopy.EllipticSL2.ModelsProof
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # The shifted adjoint polynomial of the quarter turn in SL₂ × SL₂ -/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.MonoidalCategory
open scoped MatrixGroups CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.SpecialLinear.BinaryRoot Langlands.Global
open Polynomial

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

/-! ### The Lie algebra of a product -/

section Product

variable {k : Type u} [Field k] (G H : GroupScheme (Spec (CommRingCat.of k)))
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom (G ⊗ H).X.hom]

/-- The differentials of the two projections of a product. -/
def lieProductLinear :
    Additive (lieKernel (G ⊗ H) k) →ₗ[k] Additive (lieKernel G k) × Additive (lieKernel H k) :=
  (Lie.targetMapLinear (fst G H) k).prod (Lie.targetMapLinear (snd G H) k)

theorem lieProductLinear_injective : Function.Injective (lieProductLinear G H) := by
  intro x y h
  refine Additive.toMul.injective (Subtype.ext ?_)
  apply (productPointsEquiv G H _).injective
  apply Prod.ext
  · exact congrArg (fun z : Additive (lieKernel G k) => z.toMul.val) (congrArg Prod.fst h)
  · exact congrArg (fun z : Additive (lieKernel H k) => z.toMul.val) (congrArg Prod.snd h)

theorem lieProductLinear_surjective : Function.Surjective (lieProductLinear G H) := by
  rintro ⟨a, b⟩
  obtain ⟨p, hp⟩ := (productPointsEquiv G H _).surjective (a.toMul.val, b.toMul.val)
  have hred : Lie.reduction (G ⊗ H) p = 1 := by
    apply (productPointsEquiv G H _).injective
    rw [map_one, Lie.reduction, Lie.affineMap_apply, productPointsEquiv_naturality, hp]
    exact Prod.ext (MonoidHom.mem_ker.mp a.toMul.property)
      (MonoidHom.mem_ker.mp b.toMul.property)
  refine ⟨Additive.ofMul ⟨p, hred⟩, Prod.ext ?_ ?_⟩
  · apply Additive.toMul.injective
    apply Subtype.ext
    exact congrArg Prod.fst hp
  · apply Additive.toMul.injective
    apply Subtype.ext
    exact congrArg Prod.snd hp

/-- The Lie algebra of a product is the product of the Lie algebras, through the
differentials of the two projections. -/
def lieProductEquiv :
    Additive (lieKernel (G ⊗ H) k) ≃ₗ[k] Additive (lieKernel G k) × Additive (lieKernel H k) :=
  LinearEquiv.ofBijective (lieProductLinear G H)
    ⟨lieProductLinear_injective G H, lieProductLinear_surjective G H⟩

/-- The adjoint action of a point of the product acts factorwise through its two
projections. -/
theorem lieProductEquiv_adjoint (g : Lie.AffinePoints (G ⊗ H) k)
    (x : Additive (lieKernel (G ⊗ H) k)) :
    lieProductEquiv G H (adjoint (G ⊗ H) k g x) =
      (adjoint G k (g ≫ (fst G H).hom.hom)).prodMap (adjoint H k (g ≫ (snd G H).hom.hom))
        (lieProductEquiv G H x) :=
  Prod.ext (lieKernelHomLinear_adjoint (fst G H) g x) (lieKernelHomLinear_adjoint (snd G H) g x)

/-- The shifted characteristic polynomial of the adjoint action on a product is the
product of the shifted characteristic polynomials of the two factors. -/
theorem charpoly_adjoint_sub_one_product [Module.Finite k (Additive (lieKernel G k))]
    [Module.Finite k (Additive (lieKernel H k))]
    [Module.Finite k (Additive (lieKernel (G ⊗ H) k))] (g : Lie.AffinePoints (G ⊗ H) k) :
    LinearMap.charpoly (adjoint (G ⊗ H) k g - 1) =
      LinearMap.charpoly (adjoint G k (g ≫ (fst G H).hom.hom) - 1) *
        LinearMap.charpoly (adjoint H k (g ≫ (snd G H).hom.hom) - 1) := by
  rw [← LinearMap.charpoly_prodMap, ← (lieProductEquiv G H).charpoly_conj]
  congr 1
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := (lieProductEquiv G H).surjective v
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.sub_apply,
    Module.End.one_apply, map_sub, lieProductEquiv_adjoint]
  rfl

end Product

/-! ### Trace-zero coordinates on the Lie algebra of SL₂ -/

section TraceZero

variable {k : Type u} [Field k]

local notation "L" => Additive (lieKernel (factor k) k)

/-- The entries of a `2 × 2` matrix in the positions `(0,0)`, `(0,1)` and `(1,0)`. -/
def traceZeroEntries (Y : Matrix (Fin 2) (Fin 2) k) : Fin 3 → k :=
  ![Y 0 0, Y 0 1, Y 1 0]

theorem lower_right_of_trace (Y : Matrix (Fin 2) (Fin 2) k) (hY : Y.trace = 0) :
    Y 1 1 = -Y 0 0 := by
  simpa [Matrix.trace, Fin.sum_univ_two, eq_neg_iff_add_eq_zero, add_comm] using hY

/-- The coordinates `(a, b, c)` of the trace-zero matrix with rows `(a, b)` and
`(c, -a)`. -/
def lieCoordinatesLinear : L →ₗ[k] (Fin 3 → k) where
  toFun x := traceZeroEntries (SpecialLinear.FinSucc.lieMatrix x)
  map_add' x y := by
    rw [map_add]
    funext i
    fin_cases i <;> rfl
  map_smul' c x := by
    rw [map_smul]
    funext i
    fin_cases i <;> rfl

/-- The Lie algebra of SL₂ is three-dimensional, with the coordinates of its trace-zero
matrices. -/
def lieCoordinates : L ≃ₗ[k] (Fin 3 → k) := by
  apply LinearEquiv.ofBijective (lieCoordinatesLinear (k := k))
  constructor
  · intro x y h
    have h₀ : SpecialLinear.FinSucc.lieMatrix x 0 0 = SpecialLinear.FinSucc.lieMatrix y 0 0 :=
      congrFun h 0
    have h₁ : SpecialLinear.FinSucc.lieMatrix x 0 1 = SpecialLinear.FinSucc.lieMatrix y 0 1 :=
      congrFun h 1
    have h₂ : SpecialLinear.FinSucc.lieMatrix x 1 0 = SpecialLinear.FinSucc.lieMatrix y 1 0 :=
      congrFun h 2
    apply SpecialLinear.FinSucc.lieMatrix_injective (R := CommRingCat.of k) (A := k)
    ext i j
    fin_cases i <;> fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
    · exact (lower_right_of_trace _ (SpecialLinear.FinSucc.trace_lieMatrix x)).trans
        ((congrArg Neg.neg h₀).trans
          (lower_right_of_trace _ (SpecialLinear.FinSucc.trace_lieMatrix y)).symm)
  · intro v
    obtain ⟨x, hx⟩ := SpecialLinear.FinSucc.exists_lieMatrix_eq (R := CommRingCat.of k)
      !![v 0, v 1; v 2, -v 0] (by simp [Matrix.trace, Fin.sum_univ_two])
    refine ⟨x, ?_⟩
    change traceZeroEntries (SpecialLinear.FinSucc.lieMatrix x) = v
    rw [hx]
    funext i
    fin_cases i <;> rfl

theorem finrank_lie : Module.finrank k L = 3 :=
  (lieCoordinates (k := k)).finrank_eq.trans (Module.finrank_fin_fun k)

instance : Module.Finite k L := Module.Finite.equiv (lieCoordinates (k := k)).symm

/-- The matrix of conjugation by the quarter turn in the coordinates `(a, b, c)`. -/
def rotationMatrix : Matrix (Fin 3) (Fin 3) k :=
  !![-1, 0, 0; 0, 0, -1; 0, -1, 0]

theorem traceZeroEntries_rotation (Y : Matrix (Fin 2) (Fin 2) k) (hY : Y.trace = 0) :
    traceZeroEntries ((rotation k).val * Y * ((rotation k)⁻¹).val) =
      (rotationMatrix (k := k)).toLin' (traceZeroEntries Y) := by
  have h11 := lower_right_of_trace Y hY
  simp only [traceZeroEntries, Matrix.mul_apply, Fin.sum_univ_two]
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl, Matrix.toLin'_apply]
  funext i
  fin_cases i <;>
    simp [rotation, rotationMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h11]

theorem affine_toUnit (p : rationalPoints (factor k)) :
    (toUnit _ ≫ p : Lie.AffinePoints (factor k) k) =
      GaloisPointComparison.rationalCoeffEquiv k (factor k) p := by
  apply Over.OverMorphism.ext
  rw [GaloisPointComparison.rationalCoeffEquiv_left, Over.comp_left,
    show ∀ X : Over (Spec (CommRingCat.of k)), (toUnit X).left = X.hom from fun X => by simp]
  change Spec.map (𝟙 (CommRingCat.of k)) ≫ p.left = _
  simp

theorem affinePointsEquiv_rotation :
    SpecialLinear.affinePointsEquiv (Fin 2) (CommRingCat.of k)
        (CommAlgCat.of (CommRingCat.of k) k)
        (toUnit _ ≫ (rationalMatrixEquiv k).symm (rotation k)) = rotation k := by
  rw [affine_toUnit]
  change Endoscopy.EllipticSL2.rationalMatrix k _ = _
  rw [Endoscopy.EllipticSL2.rationalMatrix_eq_root]
  exact (rationalMatrixEquiv k).apply_symm_apply (rotation k)

theorem lieCoordinates_conj_rotation :
    (lieCoordinates (k := k)).conj
        (adjoint (factor k) k (toUnit _ ≫ (rationalMatrixEquiv k).symm (rotation k)) - 1) =
      (rotationMatrix (k := k) - 1).toLin' := by
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := (lieCoordinates (k := k)).surjective v
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.sub_apply,
    Module.End.one_apply, map_sub, map_sub, Matrix.toLin'_one, LinearMap.sub_apply,
    LinearMap.id_apply]
  congr 1
  change traceZeroEntries (SpecialLinear.FinSucc.lieMatrix (adjoint (factor k) k _ x)) = _
  rw [SpecialLinear.FinSucc.lieMatrix_adjoint (n := 1), affinePointsEquiv_rotation]
  exact traceZeroEntries_rotation _ (SpecialLinear.FinSucc.trace_lieMatrix x)

theorem charpoly_rotationMatrix :
    (rotationMatrix (k := k) - 1).charpoly = X * (X + 2) ^ 2 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [rotationMatrix]
  ring

theorem charpoly_rotation :
    LinearMap.charpoly
        (adjoint (factor k) k (toUnit _ ≫ (rationalMatrixEquiv k).symm (rotation k)) - 1) =
      X * (X + 2) ^ 2 := by
  rw [← (lieCoordinates (k := k)).charpoly_conj, lieCoordinates_conj_rotation,
    Matrix.charpoly_toLin', charpoly_rotationMatrix]

theorem charpoly_one :
    LinearMap.charpoly (adjoint (factor k) k (toUnit _ ≫ (1 : rationalPoints (factor k))) - 1) =
      X ^ 3 := by
  rw [MonObj.comp_one, map_one, sub_self, LinearMap.charpoly_zero, finrank_lie]

end TraceZero

/-! ### The quarter turn -/

section Rotation

variable (k : Type u) [Field k]

theorem c_fst : c k ≫ (fst (factor k) (factor k)).hom.hom =
    (rationalMatrixEquiv k).symm (rotation k) := by
  apply (rationalMatrixEquiv k).injective
  rw [MulEquiv.apply_symm_apply]
  exact congrArg Prod.fst ((coordinates k).apply_symm_apply (rotation k, 1))

theorem c_snd : c k ≫ (snd (factor k) (factor k)).hom.hom = 1 := by
  apply (rationalMatrixEquiv k).injective
  rw [map_one]
  exact congrArg Prod.snd ((coordinates k).apply_symm_apply (rotation k, 1))

/-- The shifted adjoint characteristic polynomial of the quarter turn. -/
theorem weylPolynomial_c (hG : IsConnectedReductive (group k)) :
    weylPolynomial hG (c k) = rotationPolynomial k := by
  let _ := hG.isAffineHom
  let _ := hG.smooth
  unfold weylPolynomial
  dsimp only
  rw [charpoly_adjoint_sub_one_product, Category.assoc, Category.assoc, c_fst, c_snd,
    charpoly_rotation, charpoly_one, rotationPolynomial]
  ring

end Rotation

/-- The shifted adjoint characteristic polynomial of the quarter turn is
`X^4 (X + 2)^2`, its first nonzero coefficient is `4`, and both admissibility
predicates hold exactly when `S` contains the archimedean and dyadic places. -/
theorem discriminant : DiscriminantStatement := by
  intro hG
  have hp := weylPolynomial_c ℚ hG
  refine ⟨hp, ?_, fun S => ?_⟩
  · rw [weylDiscriminant, hp, rotationPolynomial_trailing]
  · rw [hp]
    exact ⟨rotationPolynomial_admissible_iff ℚ S, rotationPolynomial_adelicAdmissible_iff ℚ S⟩

end Langlands.Stabilization.Geometric.Descent.SL2Pair
