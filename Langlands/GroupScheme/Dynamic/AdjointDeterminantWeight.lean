import Langlands.GroupScheme.Dynamic.AdjointDeterminantLine
import Langlands.GroupScheme.Dynamic.UnipotentWeightProjector
import Langlands.GroupScheme.Torus.GmEndomorphismsProof

/-! # The adjoint determinant line is a weight line -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.GroupScheme.Dynamic

open _root_.Langlands.GroupScheme.GeneralLinear

section Coefficients

variable {K : Type u} [Field K] {n : Type} [Fintype n] [DecidableEq n]
  (ψ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ groupScheme n (CommRingCat.of K))

/-- The `T ^ a`-coefficients of `ψ(T) v` are the weight projections `E_a v` of a constant
vector `v`. -/
theorem coeff_weightMatrix_mulVec (v : n → K) (a : ℤ) (s : n) :
    (((weightMatrix ψ : Matrix n n (LaurentPolynomial K)) *ᵥ
        fun t => algebraMap K (LaurentPolynomial K) (v t)) s).coeff a =
      (weightProjector ψ a *ᵥ v) s := by
  simp only [Matrix.mulVec, dotProduct, weightProjector_apply]
  have key : ∀ (p : LaurentPolynomial K) (r : K),
      p * algebraMap K (LaurentPolynomial K) r = r • p := by
    intro p r
    rw [Algebra.smul_def, mul_comm]
  simp only [key, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_comm]

end Coefficients

section WeightLine

variable {F : Type u} [Field F] {G P U : GroupScheme (Spec (CommRingCat.of F))}
  {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G} {iP : P ⟶ G} {iU : U ⟶ G}
  (hP : (parabolic χ).IsRepresentedBy iP) (hU : (unipotent χ).IsRepresentedBy iU)
  [IsAffineHom G.X.hom] [IsAffineHom U.X.hom] [IsAffine P.X.left]
  {N d : ℕ} (cG : Lie.FiniteCoordinates G N) (cU : Lie.FiniteCoordinates U d)

include hP hU in
/-- For a cocharacter `ν` of the represented parabolic `P`, the determinant vector of
`Lie U` lies in a single weight space of `ν` acting through `⋀^d Ad`. -/
theorem exists_weightProjector_mulVec_adjointExteriorCoordinates
    (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ P) :
    ∃ w : ℤ, ∀ a : ℤ,
      weightProjector ((ν ≫ iP) ≫ adjointExteriorRepresentation cG (d := d)) a *ᵥ
          adjointExteriorCoordinates cG cU iU (CommAlgCat.of (CommRingCat.of F) F) =
        if a = w then adjointExteriorCoordinates cG cU iU (CommAlgCat.of (CommRingCat.of F) F)
        else 0 := by
  obtain ⟨w, hw⟩ := Gm.exists_eq_multiplication (CommRingCat.of F)
    (ν ≫ (adjointDeterminantCharacter hP hU cU).toMul)
  refine ⟨w, fun a => ?_⟩
  let L := CommAlgCat.of (CommRingCat.of F) (LaurentPolynomial F)
  let A₀ := CommAlgCat.of (CommRingCat.of F) F
  let t := (Gm.algebraPointsEquiv (R := CommRingCat.of F) (LaurentPolynomial F)).symm
    (cocharacterLaurentUnit (CommRingCat.of F))
  let p : P.affinePoints L := t ≫ ν.hom.hom
  have hchar := adjointExteriorCoordinates_character_action hP hU cG cU L p
  have hnat := adjointExteriorCoordinates_naturality cG cU (iU := iU)
    (CommAlgCat.ofHom (Algebra.ofId F (LaurentPolynomial F)) : A₀ ⟶ L)
  have hs : @Units.val L _ (Gm.affinePointsEquiv ((algSpec (CommRingCat.of F)).obj (Opposite.op L)).hom
      (p ≫ (adjointDeterminantCharacter hP hU cU).toMul.hom.hom)) =
        (LaurentPolynomial.T w : LaurentPolynomial F) := by
    have h1 : p ≫ (adjointDeterminantCharacter hP hU cU).toMul.hom.hom =
        Gm.universalPoint (CommRingCat.of F) ≫
          (multiplication (Gm (Spec (CommRingCat.of F))).toGrp w).hom.hom := by
      rw [← hw, universalPoint_eq_algebraPointsEquiv_symm]
      rfl
    rw [h1]
    exact Gm.endUnit_multiplication (CommRingCat.of F) w
  rw [hs, MatrixRepresentation.affineAction_apply, hnat] at hchar
  funext s
  have h2 := congrArg (fun v => (v s).coeff a) hchar
  simp only at h2
  have hW : weightMatrix ((ν ≫ iP) ≫ adjointExteriorRepresentation cG (d := d)) =
      (adjointExteriorRepresentation cG (d := d)).affineMatrix L (p ≫ iP.hom.hom) := rfl
  rw [← coeff_weightMatrix_mulVec, hW]
  refine h2.trans ?_
  rw [Pi.smul_apply, smul_eq_mul]
  change (LaurentPolynomial.T w * LaurentPolynomial.C
    (adjointExteriorCoordinates cG cU iU (CommAlgCat.of (CommRingCat.of F) F) s)).coeff a = _
  rw [mul_comm, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  by_cases h : a = w
  · subst h
    simp
  · rw [ite_eq_right_iff.mpr fun h' => absurd h'.symm h, ite_eq_right_iff.mpr fun h' => absurd h' h]
    rfl

end WeightLine

end Langlands.GroupScheme.Dynamic
