import Langlands.GroupScheme.Rational.RootPointLieNaturality
import Langlands.GroupScheme.IntegralModel.VectorModelLieComparison

/-! # Weight coordinates of root points and their intrinsic Lie vectors -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.RelativeRoot

variable {k : Type u} [Field k]
  {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {U : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom U.X.hom]

omit [IsAffineHom U.X.hom] in
/-- Natural vector coordinates of rational points agree with those of the corresponding points
with coefficients in `k`. -/
theorem toAdd_vectorAffineCoordinates_rationalCoeffEquiv {n : ℕ}
    {e : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ U.X) ≃* Multiplicative (Fin n → Γ(T.left, ⊤))}
    (he : IsNaturalVectorCoordinates e) (g : rationalPoints U) :
    (vectorAffineCoordinates e k (GaloisPointComparison.rationalCoeffEquiv k U g)).toAdd =
      rationalCoordinateVector e g := by
  funext j
  change (Scheme.ΓSpecIso (CommRingCat.of k)).hom
    ((e _ ((Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso k).hom ≫ g)).toAdd j) = _
  rw [he _ _ (Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso k).hom]
  rfl

/-- **Weight coordinates of a root point.** For a representative `j : U ⟶ G` of the root
subgroup of a nonzero character `a` without higher roots and weight coordinates `e` on `U`, the
weight coordinates of a point of `U` are the Lie coordinates of the preimage, under the
differential of `j`, of the intrinsic Lie vector of the corresponding root point. -/
theorem vectorLieCoordinates_representedRootLieEquiv_symm_rootPointLieEquiv
    (hS : IsSplitTorus S.toGrp) (i : S.toGrp ⟶ G) {a : characterLattice S} (ha : a ≠ 0)
    (hhigh : HasNoHigherRoots i a) {j : U ⟶ G} (hj : (subgroup i a).IsRepresentedBy j)
    {n : ℕ} {e : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ U.X) ≃* Multiplicative (Fin n → Γ(T.left, ⊤))}
    (he : IsWeightVectorCoordinates (subgroupAction i a j hj) a e) (g : rationalPoints U) :
    vectorLieCoordinates e he.1 (CommAlgCat.of k k)
        ((representedRootLieEquiv hS i ha hhigh hj).symm
          (rootPointLieEquiv hS i ha hhigh (Additive.ofMul (hj.pointsEquiv _ g)))) =
      rationalCoordinateVector e g := by
  let c := weightVectorCoordinatesOfNoHigherRoots hS i ha hhigh hj
  have hrep : (representedRootLieEquiv hS i ha hhigh hj).symm
      (rootPointLieEquiv hS i ha hhigh (Additive.ofMul (hj.pointsEquiv _ g))) =
      vectorPointLieEquiv c.2.val c.2.property.1 (CommAlgCat.of k k)
        (Additive.ofMul (GaloisPointComparison.rationalCoeffEquiv k U g)) := by
    apply (representedRootLieEquiv hS i ha hhigh hj).injective
    rw [LinearEquiv.apply_symm_apply, rootPointLieEquiv_eq_represented hS i ha hhigh hj]
    apply Subtype.ext
    rw [representedRootPointLieEquiv_apply, representedRootLieEquiv_coe]
  rw [hrep, vectorPointLieEquiv_eq_of_weight hS ha c.2.property he,
    vectorLieCoordinates_vectorPointLieEquiv, toMul_ofMul,
    toAdd_vectorAffineCoordinates_rationalCoeffEquiv he.1]

end Langlands.GroupScheme.RelativeRoot
