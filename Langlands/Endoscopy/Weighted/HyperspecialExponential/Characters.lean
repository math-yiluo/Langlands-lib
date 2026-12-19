import Langlands.Endoscopy.Weighted.HyperspecialExponential.LieBound
import Langlands.Representation.Plancherel.RationalCharacterValuation

/-! # Rational characters of an exponential pair -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.IntegralExponential

open GroupScheme CharZeroLocalField Plancherel FML

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "R" => CommRingCat.of F

private def charPoints (χ : rationalCharacters G) (T : Over (Spec R)) :
    (T ⟶ G.X) →* (T ⟶ (GeneralLinear.groupScheme (Fin 1) R).X) :=
  (GeneralLinear.pointsEquiv _ _ T).symm.toMonoidHom.comp
    ((Matrix.GeneralLinearGroup.scalar (Fin 1)).comp (characterEval χ T))

private theorem charPoints_apply (χ : rationalCharacters G) (T : Over (Spec R)) (x : T ⟶ G.X) :
    GeneralLinear.pointsEquiv _ _ T (charPoints χ T x) =
      Matrix.GeneralLinearGroup.scalar (Fin 1) (characterEval χ T x) :=
  MulEquiv.apply_symm_apply _ _

private theorem charPoints_nat (χ : rationalCharacters G)
    {T T' : Over (Spec R)} (a : T' ⟶ T) (x : T ⟶ G.X) :
    charPoints χ T' (a ≫ x) = a ≫ charPoints χ T x := by
  apply (GeneralLinear.pointsEquiv _ _ _).injective
  rw [GeneralLinear.pointsEquiv_naturality, charPoints_apply, charPoints_apply,
    characterEval_naturality, Matrix.GeneralLinearGroup.map_scalar]
  rfl

private def charRep (χ : rationalCharacters G) : MatrixRepresentation G (Fin 1) :=
  homOfPoints (charPoints χ) (charPoints_nat χ)

private theorem charRep_entry (χ : rationalCharacters G) (g : rationalPoints G) :
    ((charRep χ).rationalMatrix g : Matrix (Fin 1) (Fin 1) F) 0 0 =
      (rationalCharacterEval χ g : F) := by
  rw [MatrixRepresentation.rationalMatrix_apply, charRep, comp_homOfPoints _ (charPoints_nat χ),
    charPoints_apply,
    Matrix.GeneralLinearGroup.map_scalar, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq]
  rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] [IsAffineHom G.X.hom]

local notation "dim" => Module.finrank F (Additive (lieKernel G F))

variable {X : Additive (lieKernel G F)} {g : rationalPoints G}

private theorem char_integral (h : WaldspurgerGroupBound F G) (ht : IsTopNilpotent G X)
    (hx : IsLieExponential G X g) [LocallyOfFiniteType G.X.hom] (χ : rationalCharacters G) :
    (rationalCharacterEval χ g : F) ∈ 𝒪[F] ∧ (rationalCharacterEval χ g⁻¹ : F) ∈ 𝒪[F] := by
  rw [← charRep_entry, ← charRep_entry, map_inv]
  obtain ⟨e, -, he, hp⟩ := dimension_bound h
  have hs := hx 1 (charRep χ)
  rcases Nat.eq_zero_or_pos dim with hd | hd
  · have hzero : X = 0 := by
      apply ((Lie.finiteCoordinates G).equiv (.of R F)).injective
      funext i
      exact False.elim (by have := i.isLt; omega)
    have hs' : HasSum (fun n : ℕ => (n.factorial : F)⁻¹ •
        ((charRep χ).kernelDifferential F X) ^ n) (1 : Matrix (Fin 1) (Fin 1) F) := by
      convert hasSum_ite_eq (0 : ℕ) (1 : Matrix (Fin 1) (Fin 1) F) using 1
      funext n
      cases n <;> simp [hzero]
    have hu : (charRep χ).rationalMatrix g = 1 := Units.ext (hs.unique hs')
    simp [hu]
  · have hp' : 1 * e + 1 < residueChar F :=
      lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right e hd) 1) hp
    have ha := ht 1 (charRep χ)
    have hi := (integral_iff (B := (charRep χ).rationalMatrix g) ha he hp' hs).mp
      (integral_fin_one ha)
    exact ⟨hi.1 0 0, hi.2 0 0⟩

/-- The rational characters of the group element of the pair have unit values. -/
theorem mem_normKernel (h : WaldspurgerGroupBound F G) (ht : IsTopNilpotent G X)
    (hx : IsLieExponential G X g) [LocallyOfFiniteType G.X.hom] :
    g ∈ rationalCommonNormKernel G := by
  rw [mem_rationalCommonNormKernel_iff_valuation]
  intro χ
  obtain ⟨ha, hb⟩ := char_integral h ht hx χ
  apply WithTop.coe_injective
  rw [← rationalCharacterValuation_ord, WithTop.coe_zero]
  refine le_antisymm ?_ ((ord_nonneg_iff_mem_integer F _).mpr ha)
  calc
    _ ≤ ord F (rationalCharacterEval χ g : F) + ord F (rationalCharacterEval χ g⁻¹ : F) :=
      le_add_of_nonneg_right ((ord_nonneg_iff_mem_integer F _).mpr hb)
    _ = 0 := by rw [← ord_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
      Units.val_one, ord_one]

end Langlands.Endoscopy.Weighted.IntegralExponential
