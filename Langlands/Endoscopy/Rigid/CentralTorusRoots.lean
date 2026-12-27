import Langlands.Endoscopy.Rigid.TorusTateNakayama.LevelHoms
import Langlands.Endoscopy.TransferFactor.TorusConjugationDescent
import Langlands.GroupScheme.Rational.CentralPointRoots

/-! # Roots are trivial on central torus points

Let `T → G` be a homomorphism from a torus over `F` into a group `G` that is connected reductive
over a separable closure `K`. If the image in `G(K)` of a point `y ∈ T(K)` is central in the
abstract group `G(K)`, then every root of `T_K` in `G_K` takes the value `1` at `y`.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Endoscopy.TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- The base change of an affine group scheme is affine. -/
local instance centralRootsBaseChangeAffine {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- The base change of a group scheme locally of finite type is locally of finite type. -/
local instance centralRootsBaseChangeFiniteType {G : GroupScheme (Spec (CommRingCat.of F))}
    [LocallyOfFiniteType G.X.hom] :
    LocallyOfFiniteType ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- **Roots kill central torus points.** Let `i : T → G` be a homomorphism from a torus over `F`
with `G_K` connected reductive, `K` separably closed. If `y ∈ T(K)` has central image in the group
`G(K)`, every root `α` of `T_K` in `G_K` takes the value `1` at `y`. -/
theorem rationalCharacterEval_root_eq_one_of_mem_center [IsSepClosed K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (y : affinePoints T.toGrp (CommAlgCat.of F K))
    (hy : affinePointsTarget T.toGrp i (CommAlgCat.of F K) y ∈
      Subgroup.center (affinePoints G (CommAlgCat.of F K)))
    {α : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)}
    (hα : α ∈ roots (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i)) :
    rationalCharacterEval ((rationalCharacters.equivCharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)).symm α)
      ((basePointsEquiv F K T).symm y) = 1 := by
  have : Smooth ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom :=
    IsConnectedReductive.smooth hG
  set t := (basePointsEquiv F K T).symm y with ht
  have hbase : basePoints F K G
      (t ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom) =
      affinePointsTarget T.toGrp i (CommAlgCat.of F K) y := by
    rw [basePoints_eq_baseChangeCoeffEquiv']
    exact (GaloisPointComparison.baseChangeCoeffEquiv_map F K i t).trans
      (congrArg _ (MulEquiv.apply_symm_apply _ y))
  have hmem : t ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom ∈
      (GroupScheme.center ((GroupScheme.baseChange (algebraBaseMap F K)).obj G)).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of K)))) := by
    apply mem_center_of_commute_rationalPoints
    intro p
    apply (basePoints F K G).injective
    rw [map_mul, map_mul, hbase]
    exact (Subgroup.mem_center_iff.1 hy (basePoints F K G p)).symm
  have : IsAffine (Over.mk (𝟙 (Spec (CommRingCat.of K)))).left :=
    (inferInstance : IsAffine (Spec (CommRingCat.of K)))
  have hp := pointCharacters_root_eq_one_of_mem_center
    (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
    ((GroupScheme.baseChange (algebraBaseMap F K)).map i)
    (Over.mk (𝟙 (Spec (CommRingCat.of K)))) t hmem hα
  have heval : characterEval ((rationalCharacters.equivCharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)).symm α)
      (Over.mk (𝟙 (Spec (CommRingCat.of K)))) t =
      characterLattice.pointCharacters _ (Over.mk (𝟙 (Spec (CommRingCat.of K)))) t
        (Multiplicative.ofAdd α) := by
    rw [characterEval_apply, characterLattice.pointCharacters_apply]
    congr 1
  rw [rationalCharacterEval, MonoidHom.comp_apply]
  erw [heval]
  rw [hp, map_one]

end Langlands.Endoscopy.Rigid
