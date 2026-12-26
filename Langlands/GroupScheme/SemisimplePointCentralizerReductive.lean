import Langlands.GroupScheme.SemisimplePointDiagonalCentralizer
import Langlands.GroupScheme.Torus.MultiplicativeTypeCentralizerReductiveProof
import Langlands.GroupScheme.Absolute.SolvableSemisimpleCentralizer.PointRigidity
import Langlands.GroupScheme.Rational.ValuedRepresentationBaseChange
import Langlands.GroupScheme.Rational.GeometricPointHom
import Langlands.GroupScheme.Reductive.SelfAdjointRealizationProof
import Langlands.GroupScheme.Lie.AdjointDifferentialBaseChange
import Langlands.GroupScheme.Lie.SemisimpleElement
import Langlands.Algebra.AdjointCentralizerBaseChange
import Langlands.GroupScheme.AffineLinearEmbeddingProof

/-! # The connected centralizer of a semisimple point is reductive

Over a field `F` of characteristic zero, let `G` be a connected reductive group and `x` a
rational point of `G` that is semisimple in every finite-dimensional matrix representation.
Every closed subgroup `C` representing the all-test centralizer of `x` is smooth and its
identity component is connected reductive. After base change to an algebraic closure the
centralizer of `x` is the centralizer of a diagonalizable subgroup, so this is a case of the
reductivity of centralizers of groups of multiplicative type.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

namespace SemisimplePointCentralizer

variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]

/-- The base change of a rational point, as used in base change of point centralizers. -/
theorem geometricRationalPointHom_eq_symm_toUnit (G : GroupScheme (Spec (CommRingCat.of F)))
    (x : rationalPoints G) :
    geometricRationalPointHom (K := K) G x =
      (baseChangeBasePointsEquiv (Spec.map (CommRingCat.ofHom (algebraMap F K))) G).symm
        (toUnit (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F K)))) ≫ x) := by
  let r : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F K))) ⟶
      Over.mk (𝟙 (Spec (CommRingCat.of F))) :=
    Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap F K))) (by simp)
  change (baseChangeBasePointsEquiv _ G).symm (r ≫ x) = _
  rw [toUnit_unique r (toUnit _)]

set_option backward.isDefEq.respectTransparency false in
/-- Over a perfect field, a semisimple matrix stays semisimple over any extension field. -/
theorem isSemisimple_toLin'_map [PerfectField F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F)
    (hM : Module.End.IsSemisimple (Matrix.toLin' M)) :
    Module.End.IsSemisimple (Matrix.toLin' (M.map (algebraMap F K))) := by
  let e := Lie.coordinateTensorEquiv (k := F) (K := K) n
  have he : Module.End.IsSemisimple (M.toLin'.baseChange K) ↔
      Module.End.IsSemisimple (Matrix.toLin' (M.map (algebraMap F K))) :=
    e.isSemisimple_iff _ _ (LinearMap.ext fun v => Lie.coordinateTensorEquiv_baseChange M v)
  exact he.mp (Algebra.isSemisimple_baseChange M.toLin' hM)

end SemisimplePointCentralizer

open SemisimplePointCentralizer in
/-- **Centralizers of semisimple points.** Over a field of characteristic zero, let `G` be a
connected reductive group and `x` a rational point of `G` that is semisimple in every
finite-dimensional matrix representation. Every closed subgroup `j : C ⟶ G` representing the
all-test centralizer of `x` is smooth, and its identity component is connected reductive. -/
theorem semisimplePointCentralizerReductive {F : Type u} [Field F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (x : rationalPoints G) (hx : SemisimplePoint.IsSemisimple x)
    (C : GroupScheme (Spec (CommRingCat.of F))) (j : C ⟶ G)
    (hrep : (G.pointCentralizer x).IsRepresentedBy j) (hclosed : IsClosedSubgroup j) :
    ∃ hC : Smooth C.X.hom,
      letI : Smooth C.X.hom := hC
      letI : IsAffineHom G.X.hom := hG.isAffineHom
      letI : IsClosedImmersion j.hom.hom.left := hclosed
      letI : IsAffineHom C.X.hom := by
        have h : IsAffineHom (j.hom.hom.left ≫ G.X.hom) := inferInstance
        simpa only [Over.w] using h
      IsConnectedReductive (identityComponent C) := by
  let K := AlgebraicClosure F
  let b := Spec.map (CommRingCat.ofHom (algebraMap F K))
  obtain ⟨hbs, hbf, hbq⟩ := fieldExtension_fpqc F K
  let : Surjective b := hbs
  let : Flat b := hbf
  let : QuasiCompact b := hbq
  have hGK : IsConnectedReductive ((GroupScheme.baseChange b).obj G) :=
    connectedReductiveFieldExtensionStatement F K G hG
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement F G inferInstance inferInstance
  let ρK := ρ.baseChange b
  have hρK : IsClosedSubgroup ρK := ρ.isClosedSubgroup_baseChange b hρ
  let xK := geometricRationalPointHom (K := K) G x
  have hmat : (ρK.rationalMatrix xK : Matrix (Fin n) (Fin n) K) =
      (ρ.rationalMatrix x : Matrix (Fin n) (Fin n) F).map (algebraMap F K) := by
    change ((ρ.baseChange b).rationalMatrix (geometricRationalPointHom (K := K) G x) :
      Matrix (Fin n) (Fin n) K) = _
    rw [geometricRationalPointHom_apply, ρ.rationalMatrix_baseChange_geometricRationalPoint]
    rfl
  have hxK : Module.End.IsSemisimple
      (Matrix.toLin' (ρK.rationalMatrix xK : Matrix (Fin n) (Fin n) K)) := by
    rw [hmat]
    exact isSemisimple_toLin'_map K _ (hx n ρ)
  obtain ⟨H, i, hH, hcent⟩ :=
    exists_multiplicativeType_torusCentralizer_eq_pointCentralizer ρK hρK xK hxK
  have hrepK : (torusCentralizer i).IsRepresentedBy ((GroupScheme.baseChange b).map j) := by
    have h1 := hrep.baseChange b
    rw [pointCentralizer_baseChange] at h1
    have hxK : xK = (baseChangeBasePointsEquiv b G).symm (toUnit (Over.mk b) ≫ x) :=
      geometricRationalPointHom_eq_symm_toUnit (K := K) G x
    rw [hcent, hxK]
    exact h1
  have hclosedK : IsClosedSubgroup ((GroupScheme.baseChange b).map j) := hclosed.baseChange b
  obtain ⟨hCK, hred⟩ :=
    multiplicativeTypeCentralizerReductive K _ hGK H i hH _ _ hrepK hclosedK
  have hC : Smooth C.X.hom := smooth_of_baseChange b C hCK
  refine ⟨hC, ?_⟩
  let : Smooth C.X.hom := hC
  let : IsClosedImmersion j.hom.hom.left := hclosed
  let : IsAffineHom C.X.hom := by
    have h : IsAffineHom (j.hom.hom.left ≫ G.X.hom) := inferInstance
    simpa only [Over.w] using h
  change IsConnectedReductive (identityComponent C)
  apply IsConnectedReductive.of_fieldExtension (K := K)
  exact IsConnectedReductive.of_iso (IdentityComponent.baseChangeIso C (algebraMap F K)) hred

end Langlands.GroupScheme
