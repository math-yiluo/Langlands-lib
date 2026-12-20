import Langlands.Endoscopy.Weighted.RegularLieRepresentatives
import Langlands.Endoscopy.Weighted.GeometricLieProof
import Langlands.Endoscopy.Weighted.GeometricWeightProof
import Langlands.Endoscopy.LocalDuality.TorusDualityProof

/-! # Rational representatives in the geometric orbit of a Lie vector -/

namespace Langlands.Endoscopy.Weighted

open _root_.AlgebraicGeometry GroupScheme
open RationalLie GeometricLie StableOrbit
open scoped _root_.CategoryTheory.MonObj

/-- Over a Galois extension, the descended class points represent the rational
orbits in the geometric class of the given base point. -/
theorem lieClassPoint_representatives {F : Type} [Field F] (K : Type) [Field K]
    [Algebra F K] [IsGalois F K] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (x : Space G) :
    LieOrbitRepresentatives (rationalPoints G) {y | LieConjugateOver K x y}
      (lieClassPoint K G x) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let tr := classTransporter (Points K G) (extend K G x)
  constructor
  · intro c
    exact ⟨(tr c).val, (extend_endpoint K G x (tr c)).symm⟩
  · rintro y ⟨g, hg⟩
    change g • (extend K G x).val = (extend K G y).val at hg
    let t : Transporter (Points K G) (extend K G x) :=
      ⟨g, by rw [hg]; exact (extend K G y).property⟩
    have hy : endpoint K G x t = y :=
      (fixedEquiv K G).injective (Subtype.ext ((extend_endpoint K G x t).trans hg))
    let c := rationalClass _ _ t
    refine ⟨c, ?_⟩
    rw [← hy]
    exact (rationalClass_eq_iff K G x t (tr c)).mp (rationalClass_classTransporter c).symm
  · intro i j h
    have he := (rationalClass_eq_iff K G x (tr j) (tr i)).mpr h
    simpa only [tr, rationalClass_classTransporter] using he.symm

/-- If the full Lie centralizer is a maximal torus, the chosen family is
finite and meets each rational orbit exactly once. -/
theorem regularLieRepresentatives : RegularLieRepresentativesStatement := by
  intro F K _ _ _ _ _ _ _ _ G _ _ x hx
  obtain ⟨T, j, hT, hj⟩ := hx
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hd := (LocalDuality.torusDuality F K T hT.1).1
  exact ⟨((GeometricLie.weight (K := K) G x T j hj).2 hd).1,
    lieClassPoint_representatives K G x⟩

end Langlands.Endoscopy.Weighted
