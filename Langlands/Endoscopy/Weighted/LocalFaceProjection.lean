import Langlands.Endoscopy.Weighted.LocalFaceChart
import Langlands.Endoscopy.Weighted.LeviHeightProjection
import Langlands.Endoscopy.Weighted.LocalModelLevi
import Langlands.Endoscopy.Weighted.LocalModelChamber
import Langlands.Endoscopy.Weighted.LocalLieFamilyProof

/-! # Coordinates and real height projection for a containing Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Plancherel Nonstandard
open GMFamily InvariantCut
open scoped ValuativeRel CategoryTheory.MonObj

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C : LocalLevi π ρ S) (e : V ≃ₗ[ℝ] RealCocharacters D)

namespace LocalLevi
open Langlands.LinearAlgebra
set_option synthInstance.maxHeartbeats 150000
local notation "K" => SeparableClosure F
local notation "b" => algebraBaseMap F K
local notation "c" => GroupScheme.baseChange b

local instance affineBaseChangeLevi {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom] : IsAffineHom ((c).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom b)
  infer_instance

theorem torusMap_eq (ν : cocharacterLattice C.P.torus) :
    C.torusMap ν = CommGroupScheme.groupHom (ν ≫ C.torus.hom) ≫ C.Q.inclusion := by
  rw [torusMap, C.commutes, ← Category.assoc]
  rfl

theorem root_direction (ν : cocharacterLattice C.P.torus) (a : C.Q.rootIndex) :
    C.Q.rootDatum.root' a (cocharacterLattice.baseChange b C.Q.torus (ν ≫ C.torus.hom)) =
      (C.direction ν).z (D.datum.root (C.A.index a)) := by
  change C.Q.rootDatum.toLinearMap (C.Q.rootDatum.root a) _ = _
  rw [C.Q.isRootDatum.1, cocharacterLattice.baseChange_comp,
    ← FixedSubtorusReflection.latticePairing_comp, C.direction_apply, ← C.lattice, C.A.root]
  rfl

namespace FaceChart
variable {C} {ν : cocharacterLattice C.P.torus} (W : C.FaceChart ν)
    (hs : S ⊆ (C.direction ν).zeros)

theorem closed : IsClosedSubgroup W.i := by
  rw [← W.chart.inclusion]
  exact W.chart.levi.isClosedSubgroup.comp W.chart.parabolic.isClosedSubgroup

theorem reductive : IsConnectedReductive W.L := W.chart.levi.isConnectedReductive

local instance : IsAffineHom W.L.X.hom := W.reductive.isAffineHom
local instance : LocallyOfFiniteType W.L.X.hom := W.closed.locallyOfFiniteType
local instance : IsAffine W.L.X.left := isAffine_of_isAffineHom W.L.X.hom

/-- A pinning of the face Levi in the original lattice coordinates, compatible
with restriction along the embedding of the smaller Levi. -/
structure Coordinates (hs : S ⊆ (C.direction ν).zeros) where
  P : GaloisPinningData F K W.L
  L : LeviCoordinates P.toSplitPinning D (C.direction ν).zeros
  affine : IsAffineHom P.torus.toGrp.X.hom
  compatible : RationalKostant.Compatible π ρ P L
  restrict (χ : rationalCharacters W.L) :
    LeviHeight.restrict P L χ = LeviHeight.restrict C.P C.L (characterRestrict (W.fromLevi hs) χ)

/-- Restrict the split root datum to the roots perpendicular to the face
direction, retaining the ambient torus. -/
theorem nonempty_coordinates (hs : S ⊆ (C.direction ν).zeros) (hd : LeviDirections ρ S) :
    Nonempty (W.Coordinates hs) := by
  classical
  let cut : cocharacterLattice C.Q.torus := ν ≫ C.torus.hom
  let cutK := cocharacterLattice.baseChange b C.Q.torus cut
  let R := orthogonalRootPairing C.Q.rootDatum cutK
  have hindices (a : C.Q.rootIndex) :
      a ∈ orthogonalIndices C.Q.rootDatum cutK ↔ (C.A.index a).val ∈ (C.direction ν).zeros := by
    change C.Q.rootDatum.root' a cutK = 0 ↔ _
    rw [show C.Q.rootDatum.root' a cutK = _ from C.root_direction ν a]
    rfl
  let j : orthogonalIndices C.Q.rootDatum cutK ≃ (C.direction ν).zeros :=
    (C.A.index.trans (Equiv.Set.univ D.I)).subtypeEquiv hindices
  let : IsAffineHom C.Q.torus.toGrp.X.hom := C.isAffineHom_ambientTorus
  obtain ⟨_, l, _, hl, _, hreg, _⟩ := LocalModel.exists_regular_direction hd
  obtain ⟨ξ, hξ⟩ := LocalModel.exists_direction C.ambient l hl
  have hRreg (a : orthogonalIndices C.Q.rootDatum cutK) :
      R.root' a (cocharacterLattice.baseChange b C.Q.torus ξ) ≠ 0 := by
    change C.Q.rootDatum.root' a.val _ ≠ 0
    rw [hξ]
    exact hreg _
  have hr : (Dynamic.centralizer (CommGroupScheme.groupHom cut ≫ C.Q.inclusion)).IsRepresentedBy
      W.i := by rw [show CommGroupScheme.groupHom cut ≫ C.Q.inclusion = _ from
        (C.torusMap_eq ν).symm]; exact W.centralizer
  let m := Dynamic.torusFactor C.Q.inclusion (CommGroupScheme.groupHom cut) hr
  have hmi : m ≫ W.i = C.Q.inclusion := Dynamic.torusFactor_comp _ _ hr
  have hMK : IsConnectedReductive ((c).obj W.L) :=
    connectedReductiveFieldExtensionStatement F K W.L W.reductive
  have hrep := hr.baseChange b
  rw [← Dynamic.centralizer_baseChange, Dynamic.baseChangeCocharacter_comp,
    ← cocharacterLattice.groupHom_baseChange_dynamic] at hrep
  have hmK : (c).map m ≫ (c).map W.i = (c).map C.Q.inclusion := by rw [← (c).map_comp, hmi]
  have hmaxK : IsMaximalTorus (T := (CommGroupScheme.baseChange b).obj C.Q.torus) ((c).map m) :=
    IsMaximalTorus.of_comp (W.closed.baseChange b) (by rw [hmK]; exact C.Q.isMaximalTorus)
  have hroots := dynamicCentralizerRoots K _ C.Q.isConnectedReductive _ C.Q.isSplitTorus _
    C.Q.isMaximalTorus cutK _ ((c).map W.i) (W.closed.baseChange b) hrep hMK ((c).map m) hmK
  have hR : IsRootDatumOf (T := (CommGroupScheme.baseChange b).obj C.Q.torus) ((c).map m) R :=
    C.Q.isRootDatum.orthogonalRootPairing cutK ((c).map W.i) hrep ((c).map m) hmK hroots
  have : C.Q.rootDatum.IsReduced := C.Q.isReduced
  let P := LocalModel.regularPinning m hR ξ hRreg hMK C.Q.isSplitTorus hmaxK
  let L : LeviCoordinates P.toSplitPinning D (C.direction ν).zeros :=
    { weight := C.A.weight
      index := j
      root := fun a => C.A.root a.val
      pairing := fun a => C.A.pairing a.val }
  refine ⟨⟨P, L, inferInstanceAs (IsAffineHom C.Q.torus.toGrp.X.hom),
    ⟨LocalModel.preserves_regularPinning m hR ξ hRreg hMK C.Q.isSplitTorus hmaxK,
      C.ambient.action⟩, ?_⟩⟩
  intro χ
  have ht : C.P.inclusion ≫ W.fromLevi hs = CommGroupScheme.groupHom C.torus.hom ≫ m := by
    apply LeviHeightProof.cancel_closedSubgroup W.closed
    rw [Category.assoc, W.fromLevi_comp, Category.assoc, hmi, C.commutes]
  apply C.L.weight.injective
  rw [← C.lattice, LeviHeightProof.weight_restrict C.P C.L]
  change (CommGroupScheme.baseChange b).map C.torus.hom ≫ L.weight (LeviHeight.restrict P L χ) = _
  rw [LeviHeightProof.weight_restrict P L]
  have hχ : torusCharacterRestrict C.P.inclusion (characterRestrict (W.fromLevi hs) χ) =
      C.torus.hom ≫ torusCharacterRestrict m χ := by
    apply Additive.toMul.injective
    change C.P.inclusion ≫ W.fromLevi hs ≫ χ.toMul = CommGroupScheme.groupHom C.torus.hom ≫ m ≫ χ.toMul
    rw [← Category.assoc, ht, Category.assoc]
  exact (characterLattice.baseChange_precomp b C.torus.hom (torusCharacterRestrict m χ)).symm.trans
    (congrArg (characterLattice.baseChange b C.P.torus) hχ.symm)

variable {W hs e} (X : W.Coordinates hs)

theorem Coordinates.bijective (e : V ≃ₗ[ℝ] RealCocharacters D) :
    Function.Bijective (LeviHeight.eval X.P X.L ρ e) := by
  let : IsAffineHom X.P.torus.toGrp.X.hom := X.affine
  exact leviHeightStatement π ρ _ W.L X.P X.L e W.reductive X.compatible.action

/-- The height in the real central space of this face. -/
def Coordinates.height (e : V ≃ₗ[ℝ] RealCocharacters D) (g : rationalPoints C.G) :
    fixedFlat e ρ (C.direction ν).zeros :=
  LeviHeight.lift X.P X.L ρ e (X.bijective e) (W.chart.height g)

variable (U : LocalLieFamily C e)

theorem Coordinates.project_height (he : InvariantFrame ρ e)
    (a : Fin (C.parabolics.n + 1))
    (ha : SubgroupFunctor.range (C.parabolics.chart a).p ≤ Dynamic.parabolic (C.torusMap ν))
    (g : rationalPoints C.G) :
    (fixedFlat e ρ (C.direction ν).zeros).orthogonalProjectionOnto
      (LeviHeight.lift C.P C.L ρ e U.height ((C.parabolics.chart a).height g)).val =
        X.height e g := by
  apply (X.bijective e).injective
  apply AddMonoidHom.ext
  intro χ
  rw [LeviHeight.eval_projection X.P X.L π.proj π.surj X.compatible.action he,
    X.restrict, LeviHeight.lift_apply, W.height_restrict hs a ha]
  exact (LeviHeight.lift_apply X.P X.L ρ e (X.bijective e) (W.chart.height g) χ).symm

local notation "R₀" => InvariantCut.relativeRoots e ρ Set.univ
local notation "A₀" => inside e ρ S

variable (W hs)
include W hs in
/-- At a point in the radical of another refinement, the chamber height is
orthogonal to the entire fixed center of the common face. -/
theorem orthogonal_of_radical (hd : LeviDirections ρ S) (he : InvariantFrame ρ e)
    (P Q : GMFamily.parabolics R₀ A₀)
    (hp : (C.direction ν).positive e Set.univ ⊆ P.val)
    (hq : (C.direction ν).positive e Set.univ ⊆ Q.val)
    {n : rationalPoints C.G} (hn : n ∈ C.radical (C.chartVector (C.chamberEquiv e Q))) :
    (U.chamberHeight (C.chamberEquiv e) n P.val).val.val ∈
      (fixedFlat e ρ (C.direction ν).zeros)ᗮ := by
  obtain ⟨Y⟩ := W.nonempty_coordinates hs hd
  rw [U.chamberHeight_apply, ← Submodule.ker_orthogonalProjectionOnto]
  change (fixedFlat e ρ (C.direction ν).zeros).orthogonalProjectionOnto
    (LeviHeight.lift C.P C.L ρ e U.height
      ((C.parabolics.chart (C.chamberEquiv e P)).height n)).val = 0
  rw [Y.project_height U he _ ((C.chamberEquiv_le_iff e P ν).mpr hp),
    ← Y.project_height U he _ ((C.chamberEquiv_le_iff e Q ν).mpr hq), C.height_radical _ hn,
    map_zero, Submodule.coe_zero, map_zero]

end FaceChart
end LocalLevi
end Langlands.Endoscopy.Weighted
