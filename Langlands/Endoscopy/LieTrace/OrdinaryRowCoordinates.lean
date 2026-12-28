import Langlands.Endoscopy.LieTrace.OrdinaryDualGroups
import Langlands.Endoscopy.Weighted.DiagramUnramifiedSplittingProof
import Langlands.Endoscopy.Weighted.StableToralClassProof
import Langlands.GroupScheme.Torus.ToralCoordinates

/-! # Regular ordinary rows in toral coordinates -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace.OrdinaryContext

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open LocalDuality LieKernel Weighted Weighted.RationalLie StableToralClassProof
open Langlands.LinearAlgebra.RootDatumTranspose
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  (C : OrdinaryContext K G S H)

local notation "PH" => C.pinH.toSplitPinning.rootDatum
local notation "PS" => C.pinS.toSplitPinning.rootDatum
local notation "TH" => C.pinH.toSplitPinning.torus
local notation "TS" => C.pinS.toSplitPinning.torus

/-- Transport a toral point by the character pullback dual to the prescribed
identification of cocharacters. -/
def ambientCoordinates (Y : ToralPoint (pinningDatum C.pinH) K) :
    ToralPoint (pinningDatum C.pinS) K :=
  Y.comp (transpose PH PS C.ell).toLinearMap

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
theorem transpose_eq_pullback (a : TH ≅ TS)
    (ha : ∀ t : cocharacterLattice TH, t ≫ a.hom = C.ell t) (χ : characterLattice TS) :
    transpose PH PS C.ell χ = a.hom ≫ χ := by
  apply transpose_eq
  intro y
  rw [C.pinH.toSplitPinning.isRootDatum.1, C.pinS.toSplitPinning.isRootDatum.1,
    latticePairing_apply, latticePairing_apply, ← Category.assoc, ha]

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
theorem ambientCoordinates_apply (Y : ToralPoint (pinningDatum C.pinH) K)
    (v : lieKernel (TH).toGrp K) (hv : ∀ χ, (Lie.characterValue χ v.val : DualNumber K).snd = Y χ)
    (a : TH ≅ TS) (ha : ∀ t : cocharacterLattice TH, t ≫ a.hom = C.ell t)
    (χ : characterLattice TS) :
    C.ambientCoordinates Y χ =
      (Lie.characterValue χ (Lie.targetMap (CommGroupScheme.groupHom a.hom) K v).val :
        DualNumber K).snd := by
  change Y (transpose PH PS C.ell χ) = _
  rw [C.transpose_eq_pullback a ha, ← hv, Lie.characterValue_comp]
  rfl

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- Ambient regularity on a row is precisely regularity after transport. -/
theorem mem_rows_iff (y : Space H) :
    y ∈ C.Rows ↔ ∃ Y : ToralPoint (pinningDatum C.pinH) K,
      y ∈ stableToralClass C.pinH Y ∧ ToralRegular (C.ambientCoordinates Y) := by
  constructor
  · rintro ⟨g, v, a, ha, hg, hr⟩
    let Y : ToralPoint (pinningDatum C.pinH) K := (ToralCoordinates.coord v).toIntLinearMap
    refine ⟨Y, ⟨v, fun _ => rfl, g, hg⟩, fun i => ?_⟩
    rw [C.ambientCoordinates_apply Y v (fun _ => rfl) a ha]
    exact hr i
  · rintro ⟨Y, ⟨v, hv, g, hg⟩, hr⟩
    obtain ⟨a, ha⟩ := DiagramUnramifiedSplittingProof.exists_iso_of_cocharacterEquiv
      C.pinH.toSplitPinning.isSplitTorus C.pinS.toSplitPinning.isSplitTorus C.ell.toIntLinearEquiv
    refine ⟨g, v, a, ha, hg, fun i => ?_⟩
    rw [← C.ambientCoordinates_apply Y v hv a ha]
    exact hr i

/-- The rational toral locus in the quasi-split group attached to a row. -/
def toralTargets (y : Space H) : Set (Space S) :=
  {x | ∃ Y : ToralPoint (pinningDatum C.pinH) K, y ∈ stableToralClass C.pinH Y ∧
    ToralRegular (C.ambientCoordinates Y) ∧ x ∈ stableToralClass C.pinS (C.ambientCoordinates Y)}

variable {C} {Y Y' : ToralPoint (pinningDatum C.pinH) K} {y z : Space H}

theorem regular_of_ambient (h : C.CarriesRoots) (hr : ToralRegular (C.ambientCoordinates Y)) :
    ToralRegular Y := by
  intro i
  obtain ⟨j, -, hj⟩ := h i
  have hj' : transpose PH PS C.ell ((PS).root j) = (PH).root i := transpose_eq PH PS C.ell hj
  change Y ((PH).root i) ≠ 0
  rw [← hj']
  exact hr j

/-- The endoscopic Weyl orbit determines the ambient Weyl orbit. -/
theorem ambientCoordinates_orbit (h : C.CarriesRoots)
    (ho : toralOrbit Set.univ Y = toralOrbit Set.univ Y') :
    toralOrbit Set.univ (C.ambientCoordinates Y) =
      toralOrbit Set.univ (C.ambientCoordinates Y') := by
  obtain ⟨w, hw, rfl⟩ := toralOrbit_eq_iff.mp ho
  rw [leviWeyl_univ] at hw
  obtain ⟨v, rfl⟩ := hw
  obtain ⟨u, hu⟩ := exists_weyl_transpose h v
  apply toralOrbit_eq_iff.mpr
  rw [leviWeyl_univ]
  refine ⟨_, ⟨u, rfl⟩, ?_⟩
  ext χ
  apply congrArg Y
  change transpose PH PS C.ell (u.val.weightEquiv.symm χ) =
    v.val.weightEquiv.symm (transpose PH PS C.ell χ)
  exact v.val.weightEquiv.injective ((hu (u.val.weightEquiv.symm χ)).trans
    ((congrArg (transpose PH PS C.ell) (u.val.weightEquiv.apply_symm_apply χ)).trans
      (v.val.weightEquiv.apply_symm_apply _).symm))

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
theorem row_stable (hy : y ∈ C.Rows) (hz : z ∈ stable H K y) : z ∈ C.Rows := by
  obtain ⟨Y, hY, hr⟩ := (C.mem_rows_iff y).mp hy
  exact (C.mem_rows_iff z).mpr ⟨Y, (mem_iff_conjugate C.pinH Y hY z).mpr hz, hr⟩

/-- A row and all its stable conjugates have the same full toral target
locus, computed from any choice of diagonalization of the row. -/
theorem toralTargets_eq (h : C.CarriesRoots) (hy : y ∈ stableToralClass C.pinH Y)
    (hr : ToralRegular (C.ambientCoordinates Y)) (hz : z ∈ stable H K y) :
    C.toralTargets z = stableToralClass C.pinS (C.ambientCoordinates Y) := by
  have hz' := (mem_iff_conjugate C.pinH Y hy z).mpr hz
  ext x
  constructor
  · rintro ⟨Y', hz'', -, hx⟩
    exact mem_of_orbit_eq C.pinS hx
      (ambientCoordinates_orbit h (orbit_eq_of_mem C.pinH hz'' hz'))
  · exact fun hx => ⟨Y, hz', hr, hx⟩

/-- One regular Galois-fixed toral orbit on the endoscopic side suffices
for the whole row, including every rational orbit stably conjugate to it. -/
theorem exists_row_coordinates (h : C.CarriesRoots) (hy : y ∈ C.Rows) :
    ∃ Y : ToralPoint (pinningDatum C.pinH) K,
      ToralRegular Y ∧ ToralRegular (C.ambientCoordinates Y) ∧ IsFixedToralClass C.pinH Y ∧
      stable H K y = stableToralClass C.pinH Y ∧
      ∀ z ∈ stable H K y, C.toralTargets z = stableToralClass C.pinS (C.ambientCoordinates Y) := by
  obtain ⟨Y, hY, hr⟩ := (C.mem_rows_iff y).mp hy
  refine ⟨Y, regular_of_ambient h hr, hr, fixed_of_mem C.pinH hY,
    Set.ext fun z => (mem_iff_conjugate C.pinH Y hY z).symm, fun _ hz => ?_⟩
  exact toralTargets_eq h hY hr hz

end Langlands.Endoscopy.LieTrace.OrdinaryContext
