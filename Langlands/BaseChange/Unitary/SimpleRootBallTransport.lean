import Langlands.BaseChange.Unitary.SimpleRootBallTorus
import Langlands.BaseChange.Unitary.SimpleRootBallShells
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.BruhatTits.IntegralModels.DepthZeroInduction
import Langlands.GroupScheme.IntegralModel.KernelCentralizerOppositeSufficiency

/-! # The root and cocharacter lattices of the integral split torus -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.Geometry.Building Langlands.LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} (D : RationalRootModel M R)

open RelativeRoot

set_option quotPrecheck false in
local notation "bK" => Spec.algebraMap ↥𝒪[k] k
set_option quotPrecheck false in
local notation "b₀" => IntegralModel.residueBaseMap ↥𝒪[k]

/-- The extension of a given parametrized split torus with its generic identification. -/
structure Extension where
  S : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[k]))
  j : S.toGrp ⟶ M.model.group
  e : (CommGroupScheme.baseChange bK).obj S ≅ D.split
  split : IsSplitTorus S.toGrp
  closed : IsClosedSubgroup j
  comm : M.model.genericHom j = CommGroupScheme.groupHom e.hom ≫ D.splitInclusion

theorem extension_nonempty : Nonempty (Extension D) := by
  obtain ⟨S, j, e, hs, hc, he⟩ := exists_split_extension D
  exact ⟨S, j, e, hs, hc, he⟩

namespace Extension

variable {D} (E : Extension D)

private local instance : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
private local instance : Smooth M.model.group.X.hom := M.model_reductive.smooth

abbrev generic : ((CommGroupScheme.baseChange bK).obj E.S).toGrp ⟶ M.group :=
  M.model.genericHom E.j

theorem square : E.generic ≫ (Iso.refl M.group).hom =
    CommGroupScheme.groupHom E.e.hom ≫ D.splitInclusion := (Category.comp_id _).trans E.comm

theorem maximal : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange bK).obj E.S) E.generic := by
  unfold generic
  rw [E.comm]
  let e' : ((CommGroupScheme.baseChange bK).obj E.S).toGrp ≅ D.split.toGrp :=
    { hom := CommGroupScheme.groupHom E.e.hom
      inv := CommGroupScheme.groupHom E.e.inv
      hom_inv_id := congrArg CommGroupScheme.groupHom E.e.hom_inv_id
      inv_hom_id := congrArg CommGroupScheme.groupHom E.e.inv_hom_id }
  exact IsMaximalSplitTorus.iso_comp e' D.isMaximalSplitTorus_splitInclusion

theorem residue_maximal : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange b₀).obj E.S)
    ((GroupScheme.baseChange b₀).map E.j) := by
  let : HenselianLocalRing ↥𝒪[k] := Langlands.BruhatTits.IntegralModels.henselianLocalRing_integer
  have hg : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange bK).obj E.S)
      ((GroupScheme.baseChange bK).map E.j) := by
    apply (IsMaximalSplitTorus.comp_iso_iff _ M.model.genericIso).mp
    exact E.maximal
  exact isMaximalSplitTorus_residue_of_generic
    (IsLocalRing.residue_surjective : Function.Surjective
      (algebraMap ↥𝒪[k] (IsLocalRing.ResidueField ↥𝒪[k]))) M.model.group
    (M.reductive.of_iso M.model.genericIso) E.S E.split E.j E.closed hg

/-- Lift a character of the given torus through its generic identification. -/
def char : characterLattice D.split ≃+ characterLattice E.S :=
  (characterLattice.congr E.e).symm.trans (characterLattice.baseChangeEquiv bK E.S E.split).symm

/-- Lift a cocharacter of the given torus through its generic identification. -/
def cochar : cocharacterLattice D.split ≃+ cocharacterLattice E.S :=
  (cocharacterLattice.congr E.e).symm.trans (cocharacterLattice.baseChangeEquiv bK E.S E.split).symm

abbrev genChar (a : characterLattice D.split) := characterLattice.baseChange bK E.S (E.char a)

@[simp] theorem congr_char (a : characterLattice D.split) :
    characterLattice.congr E.e (E.genChar a) = a := by
  change characterLattice.congr E.e (characterLattice.baseChangeEquiv bK E.S E.split
    ((characterLattice.baseChangeEquiv bK E.S E.split).symm ((characterLattice.congr E.e).symm a))) = a
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

@[simp] theorem congr_cochar (ν : cocharacterLattice D.split) :
    cocharacterLattice.congr E.e (cocharacterLattice.baseChange bK E.S (E.cochar ν)) = ν := by
  change cocharacterLattice.congr E.e (cocharacterLattice.baseChangeEquiv bK E.S E.split
    ((cocharacterLattice.baseChangeEquiv bK E.S E.split).symm
      ((cocharacterLattice.congr E.e).symm ν))) = ν
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

theorem pairing (a : characterLattice D.split) (ν : cocharacterLattice D.split) :
    latticePairing E.S (E.char a) (E.cochar ν) = latticePairing D.split a ν := by
  rw [← latticePairing_baseChange bK, ← latticePairing_congr E.e, E.congr_cochar]
  rw [E.congr_char]

theorem root {a : characterLattice D.split} (ha : a ∈ relativeRoots D.splitInclusion) :
    E.genChar a ∈ relativeRoots (T := (CommGroupScheme.baseChange bK).obj E.S) E.generic := by
  apply (roots_mem_of_transport_iff E.e (Iso.refl M.group) E.square (E.genChar a)).mp
  rwa [E.congr_char]

theorem subgroup_eq (a : characterLattice D.split) :
    subgroup E.generic (E.genChar a) = subgroup D.splitInclusion a := by
  rw [← subgroup_comap_of_transport E.e (Iso.refl M.group) E.square, E.congr_char]
  ext U x
  rw [SubgroupFunctor.mem_comap]
  simp

theorem generic_cochar (ν : cocharacterLattice D.split) :
    Dynamic.baseChangeCocharacter bK (CommGroupScheme.groupHom (E.cochar ν)) ≫ E.generic =
    CommGroupScheme.groupHom ν ≫ D.splitInclusion := by
  unfold generic
  rw [E.comm, ← Category.assoc, ← cocharacterLattice.groupHom_baseChange_dynamic]
  exact congrArg (fun z => CommGroupScheme.groupHom z ≫ D.splitInclusion) (E.congr_cochar ν)

end Extension

end Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall
