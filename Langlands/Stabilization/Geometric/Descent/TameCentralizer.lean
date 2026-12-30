import Langlands.Stabilization.Geometric.Descent.TameFixedSpace
import Langlands.Stabilization.Geometric.Descent.DescendantLevelsLocal
import Langlands.Stabilization.Geometric.Descent.RationalComponentRatioProof
import Langlands.Stabilization.Singular.NeutralTangentProof
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability
import Langlands.GroupScheme.IntegralModel.LocalCompactPoints
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

/-! # Centralizers and the tame part in a central quotient -/

noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.CartesianMonoidalCategory
open scoped Classical CategoryTheory.MonObj ValuativeRel Matrix
open Langlands.AlgebraicGeometry.PointTopology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
universe u

namespace Langlands.Stabilization.Geometric.Descent
open GroupScheme CharZeroLocalField KazhdanPatterson

section Adjoint
variable {F : Type u} [Field F] {Q : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom Q.X.hom]

private theorem mem_lie_pointCentralizer_iff (y : rationalPoints Q)
    (X : Additive (lieKernel Q F)) :
    X ∈ (Q.pointCentralizer y).lie F ↔ (adjoint Q F (toUnit _ ≫ y) - 1) X = 0 := by
  have he : Lie.constant Q (A := F) (toUnit _ ≫ y) = toUnit _ ≫ y := by
    rw [Lie.constant, Lie.affineMap_apply, ← Category.assoc]
    congr 1
    apply toUnit_unique
  rw [SubgroupFunctor.mem_lie, mem_pointCentralizer, LinearMap.sub_apply, Module.End.one_apply,
    sub_eq_zero]
  constructor
  · intro h
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [adjoint_val, he, mul_inv_eq_iff_eq_mul]
    exact h.symm
  · intro h
    have hh := congrArg (fun Z : Additive (lieKernel Q F) => Z.toMul.val) h
    dsimp only at hh
    rw [adjoint_val, he, mul_inv_eq_iff_eq_mul] at hh
    exact hh.symm

set_option maxHeartbeats 800000 in
private theorem adjoint_shift_coordinates [Smooth Q.X.hom] (y : rationalPoints Q) :
    let c := Lie.finiteCoordinates Q
    let e : Additive (lieKernel Q F) ≃ₗ[F] (Fin _ → F) := c.equiv (CommAlgCat.of (CommRingCat.of F) F)
    let ρ := Lie.adjointRepresentation c
    e.conj (adjoint Q F (toUnit _ ≫ y) - 1) = ((ρ.rationalMatrix y).val - 1).toLin' := by
  intro c e ρ
  let R := CommAlgCat.of (CommRingCat.of F) F
  have hy : MatrixRepresentation.rationalAffinePoint y = toUnit _ ≫ y := by
    unfold MatrixRepresentation.rationalAffinePoint
    congr 1
    apply toUnit_unique
  apply LinearMap.ext
  intro v
  obtain ⟨X, rfl⟩ := e.surjective v
  have he (U V : Additive (lieKernel Q F)) : e (U - V) = e U - e V := e.toLinearMap.map_sub U V
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply, LinearMap.sub_apply, Module.End.one_apply,
    he, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
    MatrixRepresentation.rationalMatrix_eq_affineMatrix, hy]
  exact congrArg (· - e X) (Lie.adjointRepresentation_affineAction c R (toUnit _ ≫ y) X).symm

end Adjoint

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G Q : GroupScheme (Spec (CommRingCat.of F))}

set_option maxHeartbeats 1000000 in
/-- For a compact semisimple point with unit discriminant the neutral centralizer is
unchanged on passing to the topologically semisimple part. -/
theorem neutral_tame_part [IsAffine Q.X.left] (hQ : IsConnectedReductive Q) (K : Subgroup (rationalPoints Q))
    {y t v : rationalPoints Q} (hy : y ∈ K) (hss : SemisimplePoint.IsSemisimple y)
    (hd : ValuativeRel.valuation F (weylDiscriminant hQ y) = 1) :
    letI : TopologicalSpace (rationalPoints Q) := rationalPointTopology F Q.X
    IsCompact (K : Set (rationalPoints Q)) →
    IsTopologicalJordanDecomposition (residueChar F) y t v →
    SubgroupFunctor.range (neutralι hQ y) = SubgroupFunctor.range (neutralι hQ t) := by
  intro hK h
  let : TopologicalSpace (rationalPoints Q) := rationalPointTopology F Q.X
  have := hQ.isAffineHom
  have := hQ.smooth
  have : IsAffine Q.X.left := isAffine_of_isAffineHom Q.X.hom
  let c := Lie.finiteCoordinates Q
  let ρ := Lie.adjointRepresentation c
  let e : Additive (lieKernel Q F) ≃ₗ[F] (Fin _ → F) := c.equiv (CommAlgCat.of (CommRingCat.of F) F)
  have hw : weylPolynomial hQ y = ((ρ.rationalMatrix y).val - 1).charpoly := by
    unfold weylPolynomial
    rw [← e.charpoly_conj, ← Matrix.charpoly_toLin']
    exact congrArg LinearMap.charpoly (adjoint_shift_coordinates y)
  unfold weylDiscriminant at hd
  rw [hw] at hd
  have hk := matrix_fixed_space_tame ρ K y t v hy (hss _ ρ) hd hK h
  apply Singular.neutralRange_of_lie_eq (fullCentralizer hQ y).represents
    (fullCentralizer hQ y).closed (fullCentralizer hQ t).represents (fullCentralizer hQ t).closed
  have hmem (a : rationalPoints Q) (X : Additive (lieKernel Q F)) :
      X ∈ (Q.pointCentralizer a).lie F ↔ e X ∈ LinearMap.ker ((ρ.rationalMatrix a).val.toLin' - 1) := by
    have ha : e.conj (adjoint Q F (toUnit _ ≫ a) - 1) = (ρ.rationalMatrix a).val.toLin' - 1 := by
      have hh : e.conj (adjoint Q F (toUnit _ ≫ a) - 1) = ((ρ.rationalMatrix a).val - 1).toLin' :=
        adjoint_shift_coordinates a
      rw [hh, map_sub, Matrix.toLin'_one]
      rfl
    rw [mem_lie_pointCentralizer_iff, LinearMap.mem_ker, ← ha, LinearEquiv.conj_apply_apply,
      e.symm_apply_apply, e.map_eq_zero_iff]
  exact Submodule.ext fun X => by rw [hmem, hmem, hk]

set_option maxHeartbeats 800000 in
/-- The inverse image of the neutral centralizer downstairs is the neutral centralizer of
an integral tame part upstairs, with no restriction on the component groups. -/
theorem descendant_tame_part [IsAffine G.X.left] {Z : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : Z.toGrp ⟶ G} {q : G ⟶ Q} (h : CentralQuotient i q) (M : LocalFieldIntegralModel F G)
    {g s u : rationalPoints G} (hg : g ∈ M.integralPoints)
    (hss : SemisimplePoint.IsSemisimple (rationalPoints.map q g))
    (hd : ValuativeRel.valuation F (weylDiscriminant h.target (rationalPoints.map q g)) = 1) :
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    IsTopologicalJordanDecomposition (residueChar F) g s u →
    SubgroupFunctor.range (descendantι h.target (rationalPoints.map q g) q) =
      SubgroupFunctor.range (neutralι h.source s) := by
  intro hJ
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  have := h.source.isAffineHom
  have := h.target.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine Q.X.left := isAffine_of_isAffineHom Q.X.hom
  let : TopologicalSpace (rationalPoints Q) := rationalPointTopology F Q.X
  have hc : Continuous (rationalPoints.map q) := continuous_rationalPointMap F q.hom.hom
  have hK : IsCompact (↑(M.integralPoints.map (rationalPoints.map q)) : Set (rationalPoints Q)) :=
    M.isCompact_integralPoints_localField.image hc
  have he := neutral_tame_part h.target _ (Subgroup.mem_map_of_mem _ hg) hss hd hK
    (Singular.map_topologicalJordan _ hc hJ)
  rw [(rationalComponentRatio F Z G Q i q h s).1, range_descendantι, range_descendantι, he]

end Langlands.Stabilization.Geometric.Descent
