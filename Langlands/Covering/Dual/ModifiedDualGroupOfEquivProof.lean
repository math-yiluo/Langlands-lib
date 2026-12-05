import Langlands.Covering.Dual.CoverDualInstances
import Langlands.GroupScheme.Reductive.PinnedIsomorphismProof
import Langlands.Covering.Dual.RootPairingEquivFlip

/-! # The dual group of a cover whose modified root datum is the original one

If the modified root datum of degree `n` is equivalent to `P` by an equivalence that is the
identity on indices, then the dual groups of the covers of degrees `n` and `1` are isomorphic as
pinned groups (`modifiedDualGroupOfEquiv`). In degree one the congruence lattice is the whole
cocharacter module and every coroot scale is `1`, so `P` is equivalent to the modified datum of
degree one (`modifiedRootDatumOneEquiv`). Composing, the modified data of degrees `n` and `1` are
equivalent; flipping (`rootPairingEquivFlip`) and conjugating by the identifications of the
pinnings' root data gives a based equivalence of the root data of the two pinnings, which lifts
to a pinned isomorphism by the isomorphism theorem `Langlands.GroupScheme.pinnedIsomorphism`. -/

noncomputable section

universe u

open Module
open Langlands.Covering.BrylinskiDeligne Langlands.GroupScheme

namespace Langlands.Covering.Dual

section DegreeOne

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- Every coroot scale of degree one is `1`. -/
theorem corootScale_one (P : RootDatum ι X Y) (Q : QuadraticForm ℤ Y) (i : ι) :
    corootScale P Q 1 i = 1 := by
  simp [corootScale]

variable [Finite ι] [Module.Finite ℤ Y] (P : RootDatum ι X Y) [P.IsReduced]
  (Q : QuadraticForm ℤ Y) (hQ : ∀ (i : ι) (y : Y), Q (P.coreflection i y) = Q y)

/-- In degree one the coroot scales are `1` and the congruence lattice is the whole cocharacter
module, so the inclusion `Y_{Q,1} → Y` and its transpose `X ≅ Dual Y → Dual Y_{Q,1}` form an
equivalence of `P` with the modified root datum of degree one, the identity on indices. -/
def modifiedRootDatumOneEquiv :
    RootPairing.Equiv P (modifiedRootDatum P Q 1 Nat.one_pos hQ) where
  weightMap := (P.toPerfPair.trans
    (LinearEquiv.ofTop _ (congruenceLattice_one Q.polarBilin)).dualMap).toLinearMap
  coweightMap := (LinearEquiv.ofTop _ (congruenceLattice_one Q.polarBilin)).toLinearMap
  indexEquiv := Equiv.refl ι
  weight_coweight_transpose := by
    refine LinearMap.ext fun y => LinearMap.ext fun x => ?_
    rfl
  root_weightMap := by
    funext i
    refine LinearMap.ext fun y => ?_
    have h := corootScale_mul_modifiedRoot_apply P Q 1 Nat.one_pos hQ i y
    rw [Nat.cast_one, corootScale_one, one_mul] at h
    simp only [Function.comp_apply, Equiv.refl_apply, modifiedRootDatum_root]
    rw [h]
    rfl
  coroot_coweightMap := by
    funext i
    simp only [Function.comp_apply, Equiv.refl_symm, Equiv.refl_apply, modifiedRootDatum_coroot,
      LinearEquiv.coe_coe, LinearEquiv.ofTop_apply, coe_modifiedCoroot, Nat.cast_one,
      corootScale_one, one_smul]
  bijective_weightMap := LinearEquiv.bijective _
  bijective_coweightMap := LinearEquiv.bijective _

@[simp]
theorem modifiedRootDatumOneEquiv_indexEquiv (i : ι) :
    (modifiedRootDatumOneEquiv P Q hQ).indexEquiv i = i :=
  rfl

end DegreeOne

/-- If the modified root datum of degree `n` is equivalent to `P` by an equivalence that is the
identity on indices, then for every base `b` and field `k` the dual groups of the covers of
degrees `n` and `1` are isomorphic as pinned groups. -/
theorem modifiedDualGroupOfEquiv : ModifiedDualGroupOfEquivStatement.{u} := by
  intro ι X Y _ _ _ _ P _ Q n hn hQ hf b k _
  obtain ⟨f, hf⟩ := hf
  let g : RootPairing.Equiv (modifiedRootDatum P Q n hn hQ)
      (modifiedRootDatum P Q 1 Nat.one_pos hQ) :=
    (modifiedRootDatumOneEquiv P Q hQ).comp (RootPairing.Equiv.symm _ _ f)
  let e : RootPairing.Equiv (modifiedDualPinning P Q n hn hQ b k).rootDatum
      (modifiedDualPinning P Q 1 Nat.one_pos hQ b k).rootDatum :=
    (RootPairing.Equiv.symm _ _ (modifiedDualPinningEquiv P Q 1 Nat.one_pos hQ b k)).comp
      ((rootPairingEquivFlip g).comp (modifiedDualPinningEquiv P Q n hn hQ b k))
  have he : ∀ a : ι, e.indexEquiv a = a := by
    intro a
    change f.indexEquiv.symm a = a
    exact (Equiv.symm_apply_eq _).mpr (hf a).symm
  obtain ⟨F, -⟩ := pinnedIsomorphism k _ _ (modifiedDualPinning P Q n hn hQ b k)
    (modifiedDualPinning P Q 1 Nat.one_pos hQ b k) e fun a => by
      rw [he, modifiedDualPinning_simple_iff, modifiedDualPinning_simple_iff]
  exact ⟨F⟩

end Langlands.Covering.Dual
