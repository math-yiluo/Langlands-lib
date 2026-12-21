import Langlands.Endoscopy.Weighted.TriangularOrbit
import Langlands.GroupScheme.Lie.HomogeneousCoordinates
import Langlands.GroupScheme.Lie.AdjointTangentBracket
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates
import Langlands.GroupScheme.Rational.CoordinateAction

/-! # The weights and derivatives of the coordinates of an adjoint orbit -/

noncomputable section
universe u

namespace Langlands.Endoscopy.Weighted.RationalLie

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie Matrix

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Orbit

variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom]
    (j : H ⟶ G) {n : ℕ} (c : Lie.FiniteCoordinates G n)

/-- One component of the orbit map, evaluated at the universal point. -/
def coord (X : Space G) (i : Fin n) : Lie.coordinateAlgebra H :=
  c.equiv (CharacterUnits.Coord H)
    (adjoint G (CharacterUnits.Coord H) (CharacterUnits.universalPoint H ≫ j.hom.hom)
      (lieKernelMapLinear G (Algebra.ofId k (CharacterUnits.Coord H)) X)) i

omit [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom] in
private theorem coord_natural (X : Space G) (i : Fin n)
    {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (f : B →ₐ[k] A) (v : Lie.AffinePoints H B) :
    f (c.equiv (CommAlgCat.of (CommRingCat.of k) B)
      (adjoint G B (v ≫ j.hom.hom) (lieKernelMapLinear G (Algebra.ofId k B) X)) i) =
    c.equiv (CommAlgCat.of (CommRingCat.of k) A)
      (adjoint G A (Lie.affineMap H f v ≫ j.hom.hom)
        (lieKernelMapLinear G (Algebra.ofId k A) X)) i := by
  have h := congrFun (c.naturality (CommAlgCat.ofHom f)
    (adjoint G B (v ≫ j.hom.hom) (lieKernelMapLinear G (Algebra.ofId k B) X))) i
  refine h.symm.trans ?_
  apply congrArg (fun t => c.equiv (CommAlgCat.of (CommRingCat.of k) A) t i)
  refine (adjoint_naturality G f (v ≫ j.hom.hom)
    (lieKernelMapLinear G (Algebra.ofId k B) X)).trans ?_
  rw [Lie.lieKernelMapLinear_base]
  have hv : Lie.affineMap G f (v ≫ j.hom.hom) = Lie.affineMap H f v ≫ j.hom.hom :=
    (Category.assoc _ v j.hom.hom).symm
  rw [hv]

omit [LocallyOfFiniteType G.X.hom] in
theorem eval_coord (X : Space G) (i : Fin n)
    {A : Type u} [CommRing A] [Algebra k A] (u : Lie.AffinePoints H A) :
    Lie.pointCoordinates H u (coord j c X i) =
      c.equiv (CommAlgCat.of (CommRingCat.of k) A)
        (adjoint G A (u ≫ j.hom.hom) (lieKernelMapLinear G (Algebra.ofId k A) X)) i := by
  have h : Lie.affineMap H (Lie.pointCoordinates H u) (CharacterUnits.universalPoint H) = u :=
    CharacterUnits.affinePointMap_universalPoint H (A := CommAlgCat.of (CommRingCat.of k) A) u
  have e := coord_natural j c X i (Lie.pointCoordinates H u) (CharacterUnits.universalPoint H)
  rw [h] at e
  exact e

omit [LocallyOfFiniteType G.X.hom] in
theorem self_map (x : Space G) : lieKernelMapLinear G (Algebra.ofId k k) x = x :=
  congrArg Additive.ofMul (lieKernelMap_id G x.toMul)

omit [LocallyOfFiniteType G.X.hom] in
theorem eval_coord_base (X : Space G) (i : Fin n) (u : Lie.AffinePoints H k) :
    Lie.pointCoordinates H u (coord j c X i) =
      c.equiv (CommAlgCat.of (CommRingCat.of k) k) (adjoint G k (u ≫ j.hom.hom) X) i := by
  rw [eval_coord, self_map]

/-- Reading the dual-number coordinate of the orbit map gives the bracket. -/
theorem snd_coord (X : Space G) (i : Fin n) (z : Space H) :
    (Lie.pointCoordinates H z.toMul.val (coord j c X i)).snd =
      c.equiv (CommAlgCat.of (CommRingCat.of k) k) ⁅Lie.targetMapLinear j k z, X⁆ i := by
  let R := CommRingCat.of k
  let A := CommAlgCat.of R (DualNumber k)
  let f : CommAlgCat.of R k ⟶ A := CommAlgCat.ofHom (Algebra.ofId R (DualNumber k))
  let y := Lie.targetMapLinear j k z
  let v := c.equiv (CommAlgCat.of R k) X
  rw [eval_coord]
  have h := Lie.adjointRepresentation_affineAction c A y.toMul.val
    (lieKernelMapLinear G f.hom X)
  rw [c.naturality f] at h
  have h' := congrArg (fun w : Fin n → DualNumber k => (w i).snd) h
  refine h'.symm.trans (Eq.trans ?_ (congrFun (Lie.adjointDifferentialLieHom_apply_bracket c y X) i))
  change ((((Lie.adjointRepresentation c).affineMatrix A y.toMul.val : Matrix _ _ (DualNumber k)) *ᵥ
    (fun j => (TrivSqZeroExt.inl (v j) : DualNumber k))) i).snd =
      ∑ j, (((Lie.adjointRepresentation c).affineMatrix A y.toMul.val : Matrix _ _ (DualNumber k)) i j).snd * v j
  simp only [Matrix.mulVec, dotProduct, TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl, mul_zero, zero_add,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]

variable (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H)
    (q : HomogeneousLieBasis (AutomorphicAction.conjugation j) χ)

private theorem value_sub {A : Type u} [CommRing A] [Algebra k A]
    (s : Lie.AffinePoints (Gm (Spec (CommRingCat.of k))).toGrp A) (m d : ℤ) :
    Lie.characterValue (Gm.powerHom _ (m - d)) s =
      Lie.characterValue (Gm.powerHom _ d) s⁻¹ * Lie.characterValue (Gm.powerHom _ m) s := by
  rw [sub_eq_neg_add, map_add, map_neg, ← neg_one_zsmul]
  unfold Lie.characterValue
  rw [comp_groupHom_add, comp_groupHom_zsmul, zpow_neg_one, GrpObj.inv_comp, map_mul]

omit [LocallyOfFiniteType G.X.hom] in
/-- For an input of weight `d`, the component of weight `m` has function weight `m - d`. -/
theorem eigen_coord {d m : ℤ} {X : Space G}
    (hx : X ∈ weightSpace (χ ≫ j) (Gm.powerHom _ d)) (i : Fin q.dimension)
    (hm : q.weight i = Gm.powerHom _ m) :
    CoordinateWeights.IsEigenfunction (AutomorphicAction.conjugation χ) (Gm.powerHom _ (m - d))
      (coord j (c.inBasis q.basis) X i) := by
  intro A _ _ s u
  let x := lieKernelMapLinear G (Algebra.ofId k A) X
  have hi := hx A s⁻¹
  rw [GrpObj.inv_comp] at hi
  have h := q.differential_coordinates c (CommAlgCat.of (CommRingCat.of k) A) s
    (adjoint G A (u ≫ j.hom.hom) x) i
  rw [AutomorphicAction.differential_conjugation, hm, Category.assoc] at h
  rw [eval_coord, eval_coord, AutomorphicAction.conjugation_act, MonObj.mul_comp,
    MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, map_mul, map_mul, Module.End.mul_apply,
    Module.End.mul_apply]
  rw [Grp.comp_hom_hom] at hi
  rw [hi, map_smul, map_smul, map_smul, Pi.smul_apply, smul_eq_mul, value_sub, Units.val_mul, mul_assoc]
  exact congrArg (_ * ·) h

omit [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom] in
/-- Vanishing of all lower coordinates detects membership in the weight filtration. -/
theorem mem_of_coord {N : ℤ} (y : Space G)
    (hy : ∀ (i : Fin q.dimension) (m : ℤ), q.weight i = Gm.powerHom _ m → m < N →
      (c.inBasis q.basis).equiv (CommAlgCat.of (CommRingCat.of k) k) y i = 0) :
    y ∈ weightsFrom (χ ≫ j) N := by
  let B := c.baseChangeBasis q.basis (CommAlgCat.of (CommRingCat.of k) k)
  rw [← B.sum_equivFun y]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨m, hm⟩ := Gm.powerHom_surjective k (q.weight i)
  rcases lt_or_ge m N with h | h
  · rw [show B.equivFun y i = 0 from hy i m hm.symm h, zero_smul]
    exact Submodule.zero_mem _
  · apply Submodule.smul_mem
    refine (le_iSup_of_le m (le_iSup_of_le h le_rfl) :
      weightSpace (χ ≫ j) (Gm.powerHom _ m) ≤ weightsFrom (χ ≫ j) N) ?_
    have hb := q.mem_weight i
    rw [AutomorphicAction.lieWeightSpace_conjugation, ← hm] at hb
    dsimp only [B]
    rw [Lie.FiniteCoordinates.baseChangeBasis_apply, self_map]
    exact hb

end Orbit
end Langlands.Endoscopy.Weighted.RationalLie
