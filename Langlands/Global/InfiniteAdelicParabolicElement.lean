import Langlands.Global.InfiniteAdelicComplexCocharacterGrading
import Langlands.Global.InfiniteAdelicPointTangentRange
import Langlands.Global.ReductiveInfiniteAdelicManifold
import Langlands.GroupScheme.Rational.FiniteFieldMaximalTorusTransporterReduction
import Langlands.GroupScheme.Rational.LeviCocharacterLieWeights

/-! # The parabolic element of the complexified archimedean Lie algebra -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.InfiniteAdelicGroupPoints

open Langlands.GroupScheme Langlands.Algebra.ComplexLieExtension Langlands.Algebra.HarishChandra

set_option maxHeartbeats 2000000 in
/-- A maximal torus in a Levi subgroup contains the tangent of a central cocharacter defining
the parabolic. Its adjoint action on the complexified archimedean Lie algebra has integral
spectrum, with kernel the Levi tangent span and positive sum the radical tangent span. -/
theorem exists_archimedeanParabolicElement
    (F : Type u) [Field F] [NumberField F] {G Q M V : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine Q.X.left] [LocallyOfFiniteType Q.X.hom] [IsAffine M.X.left]
    (q : Q ⟶ G) (iV : V ⟶ Q) (l : M ⟶ Q)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (t : T.toGrp ⟶ M)
    (hG : IsConnectedReductive G) (hq : IsParabolicSubgroup q)
    (hV : LeviSubgroup.IsGeometricUnipotentRadical iV) (hl : IsRationalLeviSubgroup l)
    (ht : IsMaximalTorus t) {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom) :
    let Ainf := CommAlgCat.of F (InfiniteAdeleRing F)
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    letI := smoothLieGroup F G hsmooth
    letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    let L := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G)
    let tangentSpan : Set (InfiniteAdelicGroupPoints F G) → Submodule ℂ L :=
      fun S => Submodule.span ℂ ((fun X => (1 : ℂ) ⊗ₜ[ℝ] X) '' curveTangents F hsmooth S)
    ∃ X ∈ tangentSpan
        (Set.range (GroupScheme.affinePointsTarget (G := T.toGrp) (t ≫ l ≫ q) Ainf)),
      (∀ z : ℂ, (LieAlgebra.ad ℂ L X).eigenspace z ≠ ⊥ → ∃ n : ℤ, z = n) ∧
      LinearMap.ker (LieAlgebra.ad ℂ L X) =
        tangentSpan (Set.range (M.affinePointsTarget (l ≫ q) Ainf)) ∧
      positiveEigenSubmodule X = tangentSpan (Set.range (V.affinePointsTarget (iV ≫ q) Ainf)) := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  let : IsAffineHom Q.X.hom := isAffineHom_of_isAffine _
  let : IsAffineHom M.X.hom := hl.isConnectedReductive.isAffineHom
  let : Smooth M.X.hom := hl.isConnectedReductive.smooth
  let : IsClosedImmersion iV.hom.hom.left := hV.1.isClosedSubgroup
  let : IsAffine V.X.left := isAffine_of_isAffineHom iV.hom.hom.left
  let : IsAffineHom V.X.hom := isAffineHom_of_isAffine _
  let : Smooth V.X.hom := hV.1.smooth
  let : IsClosedImmersion t.hom.hom.left := ht.2.1
  let : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom t.hom.hom.left
  let : IsAffineHom T.toGrp.X.hom := isAffineHom_of_isAffine _
  let : Smooth T.toGrp.X.hom := ht.1.smooth
  let : IsClosedImmersion (t ≫ l ≫ q).hom.hom.left :=
    (ht.2.1.comp (hl.isClosedSubgroup.comp hq.isClosedSubgroup) :
      IsClosedSubgroup (t ≫ l ≫ q))
  let : IsClosedImmersion (l ≫ q).hom.hom.left :=
    (hl.isClosedSubgroup.comp hq.isClosedSubgroup : IsClosedSubgroup (l ≫ q))
  let : IsClosedImmersion (iV ≫ q).hom.hom.left :=
    (hV.1.isClosedSubgroup.comp hq.isClosedSubgroup : IsClosedSubgroup (iV ≫ q))
  obtain ⟨_, hsmoothM⟩ := hl.isConnectedReductive.exists_smoothOfRelativeDimension
  obtain ⟨_, hsmoothV⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension _ _
    V.X.hom hV.1.smooth hV.1.connectedSpace
  obtain ⟨eT, hsmoothT⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension _ _
    T.toGrp.X.hom ht.1.smooth ht.1.connectedSpace
  obtain ⟨ψ, hcentral, -, hzero, hpos, -⟩ :=
    leviCocharacterLieWeights F G Q M V q iV l hG hq hV hl
  obtain ⟨ξ, hξ⟩ := hcentral.exists_factor_of_isMaximalTorus isSplitTorus_gm.isTorus ht
  let χ := ψ ≫ l ≫ q
  refine ⟨complexifiedCocharacterTangent F hsmooth χ, ?_,
    integral_eigenvalue_ad_complexifiedCocharacterTangent F hsmooth χ, ?_, ?_⟩
  · let := smoothChartedSpace F T.toGrp hsmoothT
    let := smoothLieGroup F T.toGrp hsmoothT
    let : LieGroup 𝓘(ℝ, smoothModel F eT) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F T.toGrp) := LieGroup.of_le (n := ∞) (by simp)
    change _ ∈ Submodule.span ℂ _
    rw [← range_extendLieHom_pointTangent F hsmoothT hsmooth (t ≫ l ≫ q)]
    refine ⟨complexifiedCocharacterTangent F hsmoothT ξ, ?_⟩
    change extendLieHom (pointTangentLieHom F hsmoothT hsmooth (t ≫ l ≫ q))
      (complexifiedCocharacterTangent F hsmoothT ξ) = _
    rw [complexifiedCocharacterTangent_naturality, ← Category.assoc, hξ]
  · rw [ker_ad_complexifiedCocharacterTangent, hzero,
      ← range_complexifiedPointTangent_eq_baseChange_realized F hsmooth hsmoothM (l ≫ q),
      range_extendLieHom_pointTangent]
  · rw [positiveEigenSubmodule_complexifiedCocharacterTangent, hpos,
      ← range_complexifiedPointTangent_eq_baseChange_realized F hsmooth hsmoothV (iV ≫ q),
      range_extendLieHom_pointTangent]

end Langlands.Global.InfiniteAdelicGroupPoints
