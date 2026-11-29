import Langlands.GroupScheme.Examples.HermitianRootCentralizerTorus
import Langlands.GroupScheme.Rational.CharacterBaseChange
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.GroupScheme.Examples.HermitianRootRationalSplitting
import Langlands.GroupScheme.Examples.HermitianRootDiagonalPoints

/-! # A character of the centralizer of the split torus of the weighted Hermitian `SU_3` -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.HermitianRoot.SchemeModel

open SU3Root Langlands.Shimura.AlgebraInvolution.SchemeModel

/-- The last index of `Index Unit`, as an index away from the pivot `Sum.inl ()`. -/
abbrev lastOffPivot : SpecialLinear.OffPivot (Sum.inl () : Index Unit) :=
  ⟨Sum.inr (Sum.inr ()), Sum.inr_ne_inl⟩

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
  [Algebra.IsQuadraticExtension k L] [Algebra.IsSeparable k L]
  {H : DiagonalForm (fieldInvolution k L) Unit}
  {w : Unit → Lˣ} {hw : ∀ i, (w i : L) = H.weight i}
  {Z : GroupScheme (Spec (CommRingCat.of k))} {j : Z ⟶ groupScheme k L H w hw}

/-- The character of `Z_L` given by the last diagonal entry, for a representative `j : Z ⟶ G`
of the centralizer of the split diagonal cocharacter: `Z_L` is identified with the diagonal
torus of `SL_3` by `centralizerSplitIso`. -/
def centralizerCharacter
    (hj : (torusCentralizer (cocharacter k L H w hw)).IsRepresentedBy j) :
    rationalCharacters (GaloisPointComparison.baseChanged k L Z) :=
  Additive.ofMul ((centralizerSplitIso hj).hom ≫
    CommGroupScheme.groupHom (splitTorus.proj (Spec (CommRingCat.of L))
      (ULift.{u} (SpecialLinear.OffPivot (Sum.inl () : Index Unit))) ⟨lastOffPivot⟩))

/-- On points, `centralizerCharacter` is the last diagonal entry of the matrix in `SL_3` of the
image under the base change of `j` and the splitting. -/
theorem characterEval_centralizerCharacter
    (hj : (torusCentralizer (cocharacter k L H w hw)).IsRepresentedBy j)
    (T : Over (Spec (CommRingCat.of L)))
    (x : T ⟶ (GaloisPointComparison.baseChanged k L Z).X) :
    ((characterEval (centralizerCharacter hj) T x : Γ(T.left, ⊤))) =
      (SpecialLinear.pointsEquiv (Index Unit) (CommRingCat.of L) T
        (x ≫ ((GroupScheme.baseChange (scalarBaseMap k L)).map j ≫
          (splittingIso k L H w hw).hom).hom.hom) : Matrix (Index Unit) (Index Unit) _)
        (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ())) := by
  rw [← centralizerSplitIso_hom_comp hj, Grp.comp_hom_hom, ← Category.assoc,
    SpecialLinear.pointsEquiv_diagonalTorus, SpecialLinear.coe_torusUnits,
    Matrix.diagonal_apply_eq]
  rw [show (Sum.inr (Sum.inr ()) : Index Unit) = (lastOffPivot : SpecialLinear.OffPivot _).1
    from rfl, SpecialLinear.torusWeights_val]
  rw [characterEval_apply]
  rfl

/-- If `s : S ⟶ Z` and the character `e : S ⟶ G_m` satisfy `s ≫ j = e ≫ cocharacter`, then the
base change of `s` followed by `centralizerSplitIso` is the base change of the character `e`,
followed by `Gm.baseChangeIso` and the diagonal cocharacter `unitCochar L`,
`t ↦ diag(t, 1, t⁻¹)`. -/
theorem baseChange_comp_centralizerSplitIso
    (hj : (torusCentralizer (cocharacter k L H w hw)).IsRepresentedBy j)
    {S : GroupScheme (Spec (CommRingCat.of k))} (s : S ⟶ Z)
    (e : S ⟶ (Gm (Spec (CommRingCat.of k))).toGrp)
    (hs : s ≫ j = e ≫ cocharacter k L H w hw) :
    (GroupScheme.baseChange (scalarBaseMap k L)).map s ≫ (centralizerSplitIso hj).hom =
      (GroupScheme.baseChange (scalarBaseMap k L)).map e ≫
        (Gm.baseChangeIso (scalarBaseMap k L)).hom ≫
          CommGroupScheme.groupHom (unitCochar L) := by
  have key : ((GroupScheme.baseChange (scalarBaseMap k L)).map s ≫
      (centralizerSplitIso hj).hom) ≫
        SpecialLinear.diagonalTorus (Sum.inl () : Index Unit) (CommRingCat.of L) =
      ((GroupScheme.baseChange (scalarBaseMap k L)).map e ≫
        (Gm.baseChangeIso (scalarBaseMap k L)).hom ≫
          CommGroupScheme.groupHom (unitCochar L)) ≫
        SpecialLinear.diagonalTorus (Sum.inl () : Index Unit) (CommRingCat.of L) := by
    rw [Category.assoc, centralizerSplitIso_hom_comp hj, ← Category.assoc, ← Functor.map_comp,
      hs, Functor.map_comp, Category.assoc, baseChange_cocharacter_splittingIso k L H w hw]
    simp only [Category.assoc]
  apply hom_ext_points
  intro T x
  have h := congrArg (fun φ => x ≫ φ.hom.hom) key
  simp only [Grp.comp_hom_hom] at h ⊢
  simp only [← Category.assoc] at h ⊢
  exact (cancel_mono _).mp h

/-- **Restriction of the centralizer character.** If `s : S ⟶ Z` and the character
`e : S ⟶ G_m` satisfy `s ≫ j = e ≫ cocharacter`, then the restriction of
`centralizerCharacter` along the base change of `s` is the base change of `-e`: the last
diagonal entry of `diag(t, 1, t⁻¹)` is `t⁻¹`. -/
theorem characterRestrict_centralizerCharacter
    (hj : (torusCentralizer (cocharacter k L H w hw)).IsRepresentedBy j)
    {S : GroupScheme (Spec (CommRingCat.of k))} (s : S ⟶ Z)
    (e : S ⟶ (Gm (Spec (CommRingCat.of k))).toGrp)
    (hs : s ≫ j = e ≫ cocharacter k L H w hw) :
    characterRestrict ((GroupScheme.baseChange (GaloisPointComparison.baseMap k L)).map s)
        (centralizerCharacter hj) =
      rationalCharacters.baseChange (GaloisPointComparison.baseMap k L)
        (-(Additive.ofMul e : rationalCharacters S)) := by
  apply rationalCharacters.ext_characterEval
  intro V x
  have hneg : ∀ (χ : rationalCharacters ((GroupScheme.baseChange
      (GaloisPointComparison.baseMap k L)).obj S)),
      characterEval (-χ) V x = (characterEval χ V x)⁻¹ := by
    intro χ
    rw [eq_inv_iff_mul_eq_one, ← characterEval_add, neg_add_cancel, characterEval_zero]
  rw [map_neg, hneg, characterEval_characterRestrict, characterEval_apply,
    characterEval_apply, rationalCharacters.baseChange_toMul]
  change Gm.pointsEquiv _ V (x ≫ (((GroupScheme.baseChange (scalarBaseMap k L)).map s ≫
      (centralizerSplitIso hj).hom) ≫ CommGroupScheme.groupHom
        (splitTorus.proj (Spec (CommRingCat.of L))
          (ULift.{u} (SpecialLinear.OffPivot (Sum.inl () : Index Unit))) ⟨lastOffPivot⟩)).hom.hom) =
    (Gm.pointsEquiv _ V (x ≫ ((GroupScheme.baseChange (scalarBaseMap k L)).map e ≫
      (Gm.baseChangeIso (scalarBaseMap k L)).hom).hom.hom))⁻¹
  rw [baseChange_comp_centralizerSplitIso hj s e hs, Grp.comp_hom_hom, ← Category.assoc,
    splitTorus.comp_proj]
  have hsplit : x ≫ ((GroupScheme.baseChange (scalarBaseMap k L)).map e ≫
      (Gm.baseChangeIso (scalarBaseMap k L)).hom ≫
        CommGroupScheme.groupHom (unitCochar L)).hom.hom =
      (x ≫ ((GroupScheme.baseChange (scalarBaseMap k L)).map e ≫
        (Gm.baseChangeIso (scalarBaseMap k L)).hom).hom.hom) ≫
          (CommGroupScheme.groupHom (unitCochar L)).hom.hom := by
    simp only [Grp.comp_hom_hom, Category.assoc]
  rw [hsplit, unitCochar, splitTorus.pointsEquiv_cocharacterLatticeEquiv_symm]
  change _ ^ (-1 : ℤ) = _
  rw [zpow_neg_one]

/-! ### Matrices of the points of the centralizer -/

/-- The matrix of the image under `j` of a rational point `z` of `Z` is the matrix in `SL_3(L)`
of the scalar extension of `z`, under the base change of `j` and the splitting. -/
theorem rationalMatrix_map_apply (z : rationalPoints Z) (a b : Index Unit) :
    rationalMatrix k L H w hw (rationalPoints.map j z) a b =
      (Scheme.ΓSpecIso (CommRingCat.of L)).hom
        ((SpecialLinear.pointsEquiv (Index Unit) (CommRingCat.of L)
          (Over.mk (𝟙 (Spec (CommRingCat.of L))))
          (GaloisPointComparison.rationalExtend k L Z z ≫
            ((GroupScheme.baseChange (scalarBaseMap k L)).map j ≫
              (splittingIso k L H w hw).hom).hom.hom) :
                Matrix (Index Unit) (Index Unit)
                  Γ((Over.mk (𝟙 (Spec (CommRingCat.of L)))).left, ⊤)) a b) := by
  rw [rationalMatrix, ← basePointsEquiv_rationalExtend, GaloisPointComparison.rationalExtend_map,
    ← splittingIso_hom_points]
  rfl

/-- **The points of the centralizer are diagonal.** For a representative `j : Z ⟶ G` of the
centralizer of the split diagonal cocharacter, the matrix of the image of every rational point
of `Z` is diagonal. -/
theorem rationalMatrix_map_eq_diagonal
    (hj : (torusCentralizer (cocharacter k L H w hw)).IsRepresentedBy j)
    (z : rationalPoints Z) :
    rationalMatrix k L H w hw (rationalPoints.map j z) =
      Matrix.diagonal fun a => rationalMatrix k L H w hw (rationalPoints.map j z) a a := by
  ext a b
  by_cases hab : a = b
  · subst hab
    rw [Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hab, rationalMatrix_map_apply, ← centralizerSplitIso_hom_comp hj,
      Grp.comp_hom_hom, ← Category.assoc, SpecialLinear.pointsEquiv_diagonalTorus,
      SpecialLinear.coe_torusUnits, Matrix.diagonal_apply_ne _ hab, map_zero]

/-- The last diagonal entry of the matrix of the image of a rational point `z` of `Z` is the value
of `centralizerCharacter` at the scalar extension of `z`. -/
theorem rationalMatrix_map_last
    (hj : (torusCentralizer (cocharacter k L H w hw)).IsRepresentedBy j)
    (z : rationalPoints Z) :
    rationalMatrix k L H w hw (rationalPoints.map j z) (Sum.inr (Sum.inr ()))
        (Sum.inr (Sum.inr ())) =
      (rationalCharacterEval (centralizerCharacter hj)
        (GaloisPointComparison.rationalExtend k L Z z) : L) := by
  rw [rationalMatrix_map_apply, ← characterEval_centralizerCharacter hj, rationalCharacterEval_val]

end Langlands.GroupScheme.HermitianRoot.SchemeModel
