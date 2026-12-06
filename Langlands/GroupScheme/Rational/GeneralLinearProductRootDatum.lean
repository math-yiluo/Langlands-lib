import Langlands.GroupScheme.Rational.GeneralLinearProductRoots
import Langlands.GroupScheme.Reductive.GeneralLinearRootDatumProof
import Langlands.GroupScheme.Reductive.SplitIsomorphismCentralizerRootData

/-! # The matrix root datum in the product diagonal lattices -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.LinearAlgebra

namespace Langlands.GroupScheme.GeneralLinearProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (n : ℕ) (I : Type u) [Fintype I] [DecidableEq I] (k : Type u) [Field k]

local notation "R" => CommRingCat.of k
local notation "coords" => Option (I × Fin n)
local notation "labels" => Fin (Fintype.card coords)
local notation "T" => diagonalFactorTorus n I R
local notation "D" => splitTorus.commGroupScheme (Spec R) (ULift labels)
local notation "P" => GeneralLinear.rootDatum labels k

/-- The indices of the roots of the product diagonal torus. An index gives the
matrix block and an ordered pair of distinct diagonal entries. -/
abbrev DiagonalRootIndex := I × {p : Fin n × Fin n // p.1 ≠ p.2}

private def coordinateLabels : coords ≃ labels :=
  Fintype.equivFin coords

private def blockHeight (c : labels) : ℤ :=
  ((Fintype.equivFin (Option I) (((coordinateLabels n I).symm c).map Prod.fst)).val : ℤ)

private def blockCocharacter : cocharacterLattice D :=
  (GeneralLinear.cocharacterCoordEquiv labels k).symm (blockHeight n I)

omit [DecidableEq I] in
private theorem mem_orthogonalIndices_blockCocharacter_iff
    (p : {p : labels × labels // p.1 ≠ p.2}) :
    p ∈ orthogonalIndices P (blockCocharacter n I k) ↔
      ((coordinateLabels n I).symm p.val.1).map Prod.fst =
        ((coordinateLabels n I).symm p.val.2).map Prod.fst := by
  change latticePairing D ((P).root p) (blockCocharacter n I k) = 0 ↔ _
  rw [GeneralLinear.latticePairing_coord, GeneralLinear.characterCoordEquiv_rootDatum_root,
    blockCocharacter, LinearEquiv.apply_symm_apply, GeneralLinear.sum_rootCoord_mul, sub_eq_zero]
  constructor
  · intro h
    exact (Fintype.equivFin (Option I)).injective (Fin.ext (Int.ofNat.inj h))
  · intro h
    exact congrArg (fun c : Option I => ((Fintype.equivFin (Option I) c).val : ℤ)) h

private def toOrthogonalIndex (a : DiagonalRootIndex n I) :
    orthogonalIndices P (blockCocharacter n I k) := by
  let e := coordinateLabels n I
  let p : {p : labels × labels // p.1 ≠ p.2} :=
    ⟨(e (some (a.1, a.2.val.1)), e (some (a.1, a.2.val.2))), by
      intro h
      exact a.2.property ((Prod.mk.inj (Option.some.inj (e.injective h))).2)⟩
  refine ⟨p, (mem_orthogonalIndices_blockCocharacter_iff n I k p).mpr ?_⟩
  change (e.symm (e (some (a.1, a.2.val.1)))).map Prod.fst =
    (e.symm (e (some (a.1, a.2.val.2)))).map Prod.fst
  rw [e.symm_apply_apply, e.symm_apply_apply]
  rfl

omit [DecidableEq I] in
private theorem toOrthogonalIndex_injective :
    Function.Injective (toOrthogonalIndex n I k) := by
  rintro ⟨i, ⟨⟨a, b⟩, hab⟩⟩ ⟨j, ⟨⟨c, d⟩, hcd⟩⟩ h
  have h₁ := congrArg (fun p : orthogonalIndices P (blockCocharacter n I k) =>
    p.val.val.1) h
  have h₂ := congrArg (fun p : orthogonalIndices P (blockCocharacter n I k) =>
    p.val.val.2) h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((coordinateLabels n I).injective h₁))
  have : b = d := (Prod.mk.inj (Option.some.inj ((coordinateLabels n I).injective h₂))).2
  subst d
  rfl

omit [DecidableEq I] in
private theorem toOrthogonalIndex_surjective :
    Function.Surjective (toOrthogonalIndex n I k) := by
  rintro ⟨⟨⟨a, b⟩, hab⟩, h⟩
  let e := coordinateLabels n I
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  have hblock := (mem_orthogonalIndices_blockCocharacter_iff n I k
    ⟨(e a, e b), hab⟩).mp h
  change (e.symm (e a)).map Prod.fst = (e.symm (e b)).map Prod.fst at hblock
  rw [e.symm_apply_apply, e.symm_apply_apply] at hblock
  rcases a with _ | ⟨i, a⟩ <;> rcases b with _ | ⟨j, b⟩
  · exact (hab rfl).elim
  · cases hblock
  · cases hblock
  · have hij : i = j := Option.some.inj hblock
    subst j
    refine ⟨⟨i, ⟨(a, b), ?_⟩⟩, rfl⟩
    intro he
    change a = b at he
    subst b
    exact hab rfl

private def orthogonalIndexEquiv :
    DiagonalRootIndex n I ≃ orthogonalIndices P (blockCocharacter n I k) :=
  Equiv.ofBijective (toOrthogonalIndex n I k)
    ⟨toOrthogonalIndex_injective n I k, toOrthogonalIndex_surjective n I k⟩

private def fullCharacterCoords : characterLattice D ≃ₗ[ℤ] (coords → ℤ) :=
  (GeneralLinear.characterCoordEquiv labels k).trans
    (LinearEquiv.funCongrLeft ℤ ℤ (coordinateLabels n I))

private def fullCocharacterCoords : cocharacterLattice D ≃ₗ[ℤ] (coords → ℤ) :=
  (GeneralLinear.cocharacterCoordEquiv labels k).trans
    (LinearEquiv.funCongrLeft ℤ ℤ (coordinateLabels n I))

omit [DecidableEq I] in
private theorem fullLatticePairing (χ : characterLattice D) (ν : cocharacterLattice D) :
    latticePairing D χ ν =
      ∑ c : coords, fullCharacterCoords n I k χ c * fullCocharacterCoords n I k ν c := by
  rw [GeneralLinear.latticePairing_coord]
  exact ((coordinateLabels n I).sum_comp (fun d =>
    GeneralLinear.characterCoordEquiv labels k χ d *
      GeneralLinear.cocharacterCoordEquiv labels k ν d)).symm

private def transportCharacter : characterLattice D ≃ₗ[ℤ] characterLattice T :=
  (fullCharacterCoords n I k).trans
    (splitTorus.characterLatticeEquiv k coords).symm.toIntLinearEquiv

private def transportCocharacter : cocharacterLattice D ≃ₗ[ℤ] cocharacterLattice T :=
  (fullCocharacterCoords n I k).trans
    (splitTorus.cocharacterLatticeEquiv k coords).symm.toIntLinearEquiv

/-- The diagonal root datum formed by retaining the roots within each block of
the full diagonal general linear root datum. -/
def diagonalRootDatum : RootDatum (DiagonalRootIndex n I) (characterLattice T)
    (cocharacterLattice T) :=
  (orthogonalRootPairing P (blockCocharacter n I k)).map (orthogonalIndexEquiv n I k).symm
    (transportCharacter n I k) (transportCocharacter n I k)

omit [DecidableEq I] in
theorem diagonalRootDatum_toLinearMap :
    (diagonalRootDatum n I k).toLinearMap = latticePairing T := by
  apply LinearMap.ext
  intro χ
  apply LinearMap.ext
  intro ν
  change latticePairing D ((transportCharacter n I k).symm χ)
    ((transportCocharacter n I k).symm ν) = latticePairing T χ ν
  rw [fullLatticePairing, splitTorus.latticePairing_eq_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  change (fullCharacterCoords n I k)
    ((fullCharacterCoords n I k).symm
      (splitTorus.characterLatticeEquiv k coords χ)) c *
      (fullCocharacterCoords n I k)
        ((fullCocharacterCoords n I k).symm
          (splitTorus.cocharacterLatticeEquiv k coords ν)) c = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

private theorem rootCoord_label_comp (a b : coords) :
    GeneralLinear.rootCoord (coordinateLabels n I a, coordinateLabels n I b) ∘
        coordinateLabels n I = Pi.single a 1 - Pi.single b 1 := by
  funext c
  simp only [Function.comp_apply, GeneralLinear.rootCoord, Pi.sub_apply, Pi.single_apply,
    Equiv.apply_eq_iff_eq]

theorem diagonalRootDatum_root_coords (a : DiagonalRootIndex n I) :
    splitTorus.characterLatticeEquiv k coords ((diagonalRootDatum n I k).root a) =
      Pi.single (some (a.1, a.2.val.1)) 1 - Pi.single (some (a.1, a.2.val.2)) 1 := by
  let p := (toOrthogonalIndex n I k a).val
  change splitTorus.characterLatticeEquiv k coords
    ((splitTorus.characterLatticeEquiv k coords).symm
      (fullCharacterCoords n I k ((P).root p))) = _
  rw [AddEquiv.apply_symm_apply]
  change GeneralLinear.characterCoordEquiv labels k ((P).root p) ∘ coordinateLabels n I = _
  rw [GeneralLinear.characterCoordEquiv_rootDatum_root]
  exact rootCoord_label_comp n I _ _

theorem diagonalRootDatum_coroot_coords (a : DiagonalRootIndex n I) :
    splitTorus.cocharacterLatticeEquiv k coords ((diagonalRootDatum n I k).coroot a) =
      Pi.single (some (a.1, a.2.val.1)) 1 - Pi.single (some (a.1, a.2.val.2)) 1 := by
  let p := (toOrthogonalIndex n I k a).val
  change splitTorus.cocharacterLatticeEquiv k coords
    ((splitTorus.cocharacterLatticeEquiv k coords).symm
      (fullCocharacterCoords n I k ((P).coroot p))) = _
  rw [AddEquiv.apply_symm_apply]
  change GeneralLinear.cocharacterCoordEquiv labels k ((P).coroot p) ∘ coordinateLabels n I = _
  rw [GeneralLinear.cocharacterCoordEquiv_rootDatum_coroot]
  exact rootCoord_label_comp n I _ _

theorem diagonalRootDatum_root (a : DiagonalRootIndex n I) :
    (diagonalRootDatum n I k).root a = matrixRootCharacter n I a.1 a.2.val.1 a.2.val.2 := by
  apply (splitTorus.characterLatticeEquiv k coords).injective
  rw [diagonalRootDatum_root_coords, characterLatticeEquiv_matrixRootCharacter]
  funext c
  simp only [Pi.sub_apply, Pi.single_apply]
  split_ifs <;> rfl

omit [DecidableEq I] in
theorem diagonalRootDatum_isReduced : (diagonalRootDatum n I k).IsReduced := by
  constructor
  intro a b h
  let e := transportCharacter n I k
  let i := (toOrthogonalIndex n I k a).val
  let j := (toOrthogonalIndex n I k b).val
  have h' : ¬ LinearIndependent ℤ ![(P).root i, (P).root j] := by
    intro hi
    apply h
    have hm := hi.map' e.toLinearMap (LinearEquiv.ker e)
    convert hm using 1
    ext c
    fin_cases c <;> rfl
  change e ((P).root i) = e ((P).root j) ∨ e ((P).root i) = -e ((P).root j)
  rcases (GeneralLinear.rootDatum_isReduced (n := labels) k).eq_or_eq_neg i j h' with he | he
  · exact Or.inl (congrArg e he)
  · exact Or.inr ((congrArg e he).trans (e.toAddEquiv.map_neg _))

theorem diagonalRootDatum_root_range :
    Set.range (diagonalRootDatum n I k).root = roots (diagonalFactorInclusion n I R) := by
  ext χ
  rw [mem_roots_diagonalFactorInclusion_iff]
  constructor
  · rintro ⟨⟨i, ⟨⟨a, b⟩, hab⟩⟩, rfl⟩
    exact ⟨i, a, b, hab, diagonalRootDatum_root n I k _⟩
  · rintro ⟨i, a, b, hab, rfl⟩
    exact ⟨⟨i, ⟨(a, b), hab⟩⟩, diagonalRootDatum_root n I k _⟩

end Langlands.GroupScheme.GeneralLinearProduct
