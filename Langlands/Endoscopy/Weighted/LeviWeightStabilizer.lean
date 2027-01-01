import Langlands.Endoscopy.Weighted.ToralLeviWeights
import Langlands.Endoscopy.Weighted.LeviCutSpaces
import Langlands.Endoscopy.DualWeylProof
import Langlands.LinearAlgebra.RootDatumCoweightFace
import Langlands.LinearAlgebra.RootDatumEllipticDescent

/-! # An invariant weight detecting the Levi Weyl subgroup -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.InvariantCut
open Nonstandard ToralMonodromy Langlands.LinearAlgebra
open RootDatumWeylChambers RootDatumEllipticDescent

section
variable {I X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype I]
  (P : RootDatum I X Y) [P.IsReduced] [Finite P.weylGroup]

private theorem mem_of_fixed_coweight (y : Y) {a : P.Aut} (ha : a ∈ P.weylGroup)
    (hy : a.coweightEquiv y = y) :
    a ∈ reflectionSubgroup P {i | P.root' i y = 0} := by
  let C := RootDatumCoweightFace.coweightFace P y
  let r := C.correction a hy
  have hw : r.weyl.val * a ∈ P.weylGroup :=
    mul_mem (reflectionSubgroup_le _ _ r.weyl.property) ha
  have hb : r.weyl.val * a ∈ basedAutomorphisms P C.base := by
    intro i
    constructor
    · intro hi
      rw [← r.index_eq ⟨i, hi⟩]
      exact (r.perm _).property
    · intro hi
      obtain ⟨j, hj⟩ := r.perm.surjective ⟨_, hi⟩
      have hji : j.val = i := (r.weyl.val * a).indexEquiv.injective
        ((r.index_eq j).symm.trans (congrArg Subtype.val hj))
      exact hji ▸ j.property
  have h : r.weyl.val * a = 1 :=
    congrArg Subtype.val (weyl_eq_one_of_mem_based C.base ⟨_, hw⟩ hb)
  rw [eq_inv_of_mul_eq_one_right h]
  exact inv_mem r.weyl.property

end

variable {D : BasedDatum.{0,0,0}} {Γ : Type*} [Group Γ] {σ : Γ →* D.datum.Aut}
  {M : Set D.I}
attribute [local instance] Fintype.ofFinite

/-- Integral weight corresponding to a coweight via the sum over the roots
of the products of their evaluations. -/
def faceWeight (D : BasedDatum.{0,0,0}) (y : D.Y) : D.X :=
  D.datum.toPerfPair.symm (coForm D.datum y)

theorem faceWeight_apply (y z : D.Y) :
    D.datum.toLinearMap (faceWeight D y) z = coForm D.datum y z :=
  LinearMap.congr_fun (D.datum.toPerfPair.apply_symm_apply (coForm D.datum y)) z

theorem faceWeight_zero (y : D.Y) (i : D.I) :
    D.datum.toLinearMap (faceWeight D y) (D.datum.coroot i) = 0 ↔ D.datum.root' i y = 0 := by
  rw [faceWeight_apply]
  have hs : coForm D.datum y (D.datum.coroot i) = coForm D.datum (D.datum.coroot i) y := by
    simp only [coForm_apply, mul_comm]
  rw [hs, ← mul_eq_zero_iff_left (show (2 : ℤ) ≠ 0 by decide), two_mul_coForm_coroot,
    mul_eq_zero_iff_left (coForm_coroot_self_pos (P := D.datum) i).ne']

theorem faceWeight_fixed (y : D.Y) (a : D.datum.Aut) (h : a.coweightEquiv y = y) :
    a.weightEquiv (faceWeight D y) = faceWeight D y := by
  apply D.datum.toPerfPair.injective
  apply LinearMap.ext
  intro z
  change D.datum.toLinearMap _ z = D.datum.toLinearMap _ z
  rw [a.toLinearMap_weightEquiv, faceWeight_apply, faceWeight_apply]
  exact (congrArg (fun t => coForm D.datum t (a.coweightEquiv z)) h.symm).trans
    (coForm_coweightEquiv a y z)

theorem exists_faceWeight (h : InvariantCut σ M) :
    ∃ x ∈ leviWeights σ M, ∀ i, i ∈ M ↔ D.datum.toLinearMap x (D.datum.coroot i) = 0 := by
  obtain ⟨z, hf, hz⟩ := h
  let y := D.datum.flip.toPerfPair.symm z
  have hy : D.datum.flip.toLinearMap y = z := D.datum.flip.toPerfPair.apply_symm_apply z
  have h0 (i : D.I) : i ∈ M ↔ D.datum.toLinearMap (faceWeight D y) (D.datum.coroot i) = 0 := by
    rw [faceWeight_zero, hz]
    exact iff_of_eq (congrArg (· = 0) (LinearMap.congr_fun hy (D.datum.root i)).symm)
  refine ⟨faceWeight D y, ⟨fun g => faceWeight_fixed y (σ g) ?_, fun i hi => (h0 i).mp hi⟩, h0⟩
  apply D.datum.flip.toPerfPair.injective
  apply LinearMap.ext
  intro x
  change D.datum.toLinearMap x ((σ g).coweightEquiv y) = D.datum.toLinearMap x y
  rw [← (σ g).toLinearMap_weightEquiv]
  change D.datum.flip.toLinearMap y _ = D.datum.flip.toLinearMap y _
  rw [hy, hf]

theorem mem_leviWeyl_of_fixed (h : InvariantCut σ M) {a : D.datum.Aut}
    (ha : a.weightEquiv ∈ leviWeyl D Set.univ)
    (hf : ∀ x ∈ leviWeights σ M, a.weightEquiv x = x) : a.weightEquiv ∈ leviWeyl D M := by
  obtain ⟨x, hx, hM⟩ := h.exists_faceWeight
  rw [leviWeyl_univ] at ha
  obtain ⟨w, hw⟩ := ha
  have he : w.val = a := RootPairing.Equiv.weightHom_injective D.datum hw
  have hw' : a ∈ D.datum.weylGroup := he ▸ w.property
  have : Finite D.datum.flip.weylGroup := Langlands.Ngo.finite_weylGroup _
  have hfix : (flipAut D.datum a).coweightEquiv x = x := by
    rw [flipAut_coweight, LinearEquiv.symm_apply_eq, hf x hx]
  have hu := mem_of_fixed_coweight D.datum.flip x
    ((mem_weylGroup_iff_flipAut D.datum a).mp hw') hfix
  have hm : {i | D.datum.flip.root' i x = 0} = M := Set.ext fun i => (hM i).symm
  rw [hm] at hu
  let f := (RootPairing.Equiv.weightHom D.datum).comp (flipAut D.datum).symm.toMonoidHom
  have hl : reflectionSubgroup D.datum.flip M ≤ (leviWeyl D M).comap f := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, hi, rfl⟩
    rw [← flipAut_reflection]
    change f (flipAut D.datum (RootPairing.Equiv.reflection D.datum i)) ∈ leviWeyl D M
    simp only [f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
      RootPairing.Equiv.weightHom_apply, RootPairing.Equiv.reflection_weightEquiv]
    exact Subgroup.subset_closure ⟨i, hi, rfl⟩
  simpa only [Subgroup.mem_comap, f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply, RootPairing.Equiv.weightHom_apply] using hl hu

end Langlands.Endoscopy.Weighted.InvariantCut
