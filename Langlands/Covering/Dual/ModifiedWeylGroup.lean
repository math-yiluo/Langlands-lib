import Langlands.Covering.Dual.ModifiedRootDatum
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-! # The Weyl group of the modified root datum -/

noncomputable section

open Function Module Set Submodule
open Langlands.Covering.BrylinskiDeligne

namespace Langlands.Covering.Dual

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
variable (P : RootDatum ι X Y) (Q : QuadraticForm ℤ Y) (n : ℕ)

section QuadraticAut

/-- The automorphisms of a root datum whose map of cocharacters preserves the quadratic form. -/
def quadraticAut : Subgroup (RootPairing.Aut P) where
  carrier := {g | ∀ y, Q (g.coweightMap y) = Q y}
  mul_mem' {g h} hg hh y := (hh (g.coweightMap y)).trans (hg y)
  one_mem' _ := rfl
  inv_mem' {g} hg y := by
    have h := hg (g.coweightEquiv.symm y)
    rw [RootPairing.Equiv.coweightMap_coweightEquiv_symm] at h
    exact h.symm

variable {P Q}

theorem quadraticAut_apply {g : RootPairing.Aut P} (hg : g ∈ quadraticAut P Q) (y : Y) :
    Q (g.coweightMap y) = Q y :=
  hg y

theorem polarBilin_coweightEquiv {g : RootPairing.Aut P} (hg : g ∈ quadraticAut P Q)
    (y z : Y) :
    Q.polarBilin (g.coweightEquiv y) (g.coweightEquiv z) = Q.polarBilin y z := by
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
    RootPairing.Equiv.coweightEquiv_apply, ← map_add, quadraticAut_apply hg]

theorem corootScale_indexEquiv {g : RootPairing.Aut P} (hg : g ∈ quadraticAut P Q) (i : ι) :
    corootScale P Q n (g.indexEquiv i) = corootScale P Q n i := by
  have h := RootPairing.Hom.coroot_coweightMap_apply P P (g.indexEquiv i) g.toHom
  rw [Equiv.symm_apply_apply] at h
  rw [corootScale, corootScale, ← quadraticAut_apply hg (P.coroot (g.indexEquiv i)), h]

theorem root'_indexEquiv (g : RootPairing.Aut P) (i : ι) (y : Y) :
    P.root' (g.indexEquiv i) y = P.root' i (g.coweightMap y) := by
  have h := RootPairing.Equiv.root'_coweightEquiv g i (g.coweightEquiv y)
  rwa [LinearEquiv.symm_apply_apply] at h

/-- The restriction to the congruence lattice of the cocharacter map of a form-preserving
automorphism. -/
def congruenceCoweightEquiv {g : RootPairing.Aut P} (hg : g ∈ quadraticAut P Q) :
    congruenceLattice Q.polarBilin n ≃ₗ[ℤ] congruenceLattice Q.polarBilin n :=
  congruenceLatticeEquiv Q.polarBilin n g.coweightEquiv (polarBilin_coweightEquiv hg)

@[simp] theorem coe_congruenceCoweightEquiv {g : RootPairing.Aut P}
    (hg : g ∈ quadraticAut P Q) (y : congruenceLattice Q.polarBilin n) :
    (congruenceCoweightEquiv n hg y : Y) = g.coweightMap y :=
  rfl

end QuadraticAut

variable (hn : 0 < n) (hQ : ∀ (i : ι) (y : Y), Q (P.coreflection i y) = Q y)
include hQ in
/-- Every element of the Weyl group preserves the quadratic form. -/
theorem weylGroup_le_quadraticAut : P.weylGroup ≤ quadraticAut P Q :=
  (Subgroup.closure_le _).mpr <| by
    rintro _ ⟨i, rfl⟩
    exact hQ i

variable [Finite ι] [P.IsReduced] [Module.Finite ℤ Y]

/-- Two automorphisms of the modified root datum with the same cocharacter map coincide. -/
theorem modifiedRootDatum_aut_ext {g h : RootPairing.Aut (modifiedRootDatum P Q n hn hQ)}
    (hc : ∀ y, g.coweightEquiv y = h.coweightEquiv y) : g = h :=
  RootPairing.Equiv.coweightHom_injective _ (congrArg MulOpposite.op (LinearEquiv.ext hc))

/-- A form-preserving automorphism of the root datum restricts to an automorphism of the modified
root datum: the cocharacter map is restricted to the congruence lattice, the character map is its
transpose, and the permutation of root indices is unchanged. -/
def modifiedAut (g : quadraticAut P Q) : RootPairing.Aut (modifiedRootDatum P Q n hn hQ) where
  weightMap := (congruenceCoweightEquiv n g.2).dualMap.toLinearMap
  coweightMap := (congruenceCoweightEquiv n g.2).toLinearMap
  indexEquiv := g.1.indexEquiv
  weight_coweight_transpose := LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  root_weightMap := by
    funext i
    refine LinearMap.ext fun y => ?_
    apply mul_left_cancel₀
      (corootScale_pos P Q n (Int.natCast_pos.mpr hn) (g.1.indexEquiv i)).ne'
    change corootScale P Q n (g.1.indexEquiv i) *
        modifiedRoot P Q n hn hQ i (congruenceCoweightEquiv n g.2 y) =
      corootScale P Q n (g.1.indexEquiv i) * modifiedRoot P Q n hn hQ (g.1.indexEquiv i) y
    rw [corootScale_mul_modifiedRoot_apply, corootScale_indexEquiv n g.2,
      corootScale_mul_modifiedRoot_apply, coe_congruenceCoweightEquiv, root'_indexEquiv]
  coroot_coweightMap := by
    funext i
    apply Subtype.ext
    change g.1.coweightMap (corootScale P Q n i • P.coroot i) =
      corootScale P Q n (g.1.indexEquiv.symm i) • P.coroot (g.1.indexEquiv.symm i)
    rw [map_zsmul, RootPairing.Hom.coroot_coweightMap_apply,
      ← corootScale_indexEquiv n g.2 (g.1.indexEquiv.symm i), Equiv.apply_symm_apply]
  bijective_weightMap := LinearEquiv.bijective _
  bijective_coweightMap := LinearEquiv.bijective _

/-- Restriction to the congruence lattice as a homomorphism of automorphism groups. -/
def modifiedAutHom : quadraticAut P Q →* RootPairing.Aut (modifiedRootDatum P Q n hn hQ) where
  toFun := modifiedAut P Q n hn hQ
  map_one' := modifiedRootDatum_aut_ext P Q n hn hQ fun _ => rfl
  map_mul' _ _ := modifiedRootDatum_aut_ext P Q n hn hQ fun _ => rfl

@[simp] theorem modifiedAutHom_apply (g : quadraticAut P Q) :
    modifiedAutHom P Q n hn hQ g = modifiedAut P Q n hn hQ g :=
  rfl

theorem coe_coweightEquiv_modifiedAutHom (g : quadraticAut P Q)
    (y : congruenceLattice Q.polarBilin n) :
    ((modifiedAutHom P Q n hn hQ g).coweightEquiv y : Y) =
      (g : RootPairing.Aut P).coweightEquiv y :=
  rfl

theorem indexEquiv_modifiedAutHom (g : quadraticAut P Q) :
    (modifiedAutHom P Q n hn hQ g).indexEquiv = (g : RootPairing.Aut P).indexEquiv :=
  rfl

/-- Restriction to the congruence lattice is faithful, since the lattice contains `n Y` and the
cocharacter module is torsion-free. -/
theorem modifiedAutHom_injective : Injective (modifiedAutHom P Q n hn hQ) := by
  have := free_of_rootDatum P
  rw [injective_iff_map_eq_one]
  intro g hg
  apply Subtype.ext
  apply RootPairing.Equiv.coweightHom_injective P
  apply congrArg MulOpposite.op
  ext y
  have h := congrArg (fun e : RootPairing.Aut (modifiedRootDatum P Q n hn hQ) =>
    (e.coweightEquiv ⟨(n : ℤ) • y, smul_mem_congruenceLattice Q.polarBilin n y⟩ : Y)) hg
  change g.1.coweightMap ((n : ℤ) • y) = (n : ℤ) • y at h
  rw [map_zsmul] at h
  exact smul_right_injective Y (Int.natCast_ne_zero.mpr hn.ne') h

theorem modifiedAutHom_reflection (i : ι) :
    modifiedAutHom P Q n hn hQ
        ⟨RootPairing.Equiv.reflection P i,
          weylGroup_le_quadraticAut P Q hQ (P.reflection_mem_weylGroup i)⟩ =
      RootPairing.Equiv.reflection (modifiedRootDatum P Q n hn hQ) i := by
  apply modifiedRootDatum_aut_ext
  intro y
  rw [RootPairing.Equiv.reflection_coweightEquiv, RootPairing.coreflection_apply]
  apply Subtype.ext
  change P.coreflection i (y : Y) =
    (y : Y) - modifiedRoot P Q n hn hQ i y • scaledCoroot P Q n i
  rw [modifiedRoot, sub_dividedRoot_smul_scaledCoroot]

theorem modifiedAutHom_mem_weylGroup {g : RootPairing.Aut P} (hg : g ∈ P.weylGroup) :
    modifiedAutHom P Q n hn hQ ⟨g, weylGroup_le_quadraticAut P Q hQ hg⟩ ∈
      (modifiedRootDatum P Q n hn hQ).weylGroup := by
  induction hg using RootPairing.weylGroup.induction with
  | mem i =>
    rw [modifiedAutHom_reflection]
    exact RootPairing.reflection_mem_weylGroup _ i
  | one =>
    rw [show (⟨1, _⟩ : quadraticAut P Q) = 1 from rfl, map_one]
    exact one_mem _
  | mul x y hx hy h₁ h₂ =>
    rw [show (⟨x * y, _⟩ : quadraticAut P Q) =
        ⟨x, weylGroup_le_quadraticAut P Q hQ hx⟩ * ⟨y, weylGroup_le_quadraticAut P Q hQ hy⟩
        from rfl, map_mul]
    exact mul_mem h₁ h₂

/-- Restriction to the congruence lattice as a homomorphism of Weyl groups. -/
def modifiedWeylGroupHom :
    P.weylGroup →* (modifiedRootDatum P Q n hn hQ).weylGroup :=
  ((modifiedAutHom P Q n hn hQ).comp
      (Subgroup.inclusion (weylGroup_le_quadraticAut P Q hQ))).codRestrict _
    fun w => modifiedAutHom_mem_weylGroup P Q n hn hQ w.2

theorem modifiedWeylGroupHom_ofIdx (i : ι) :
    modifiedWeylGroupHom P Q n hn hQ (RootPairing.weylGroup.ofIdx P i) =
      RootPairing.weylGroup.ofIdx (modifiedRootDatum P Q n hn hQ) i :=
  Subtype.ext (modifiedAutHom_reflection P Q n hn hQ i)

theorem modifiedWeylGroupHom_injective : Injective (modifiedWeylGroupHom P Q n hn hQ) := by
  intro w v h
  exact Subgroup.inclusion_injective _
    (modifiedAutHom_injective P Q n hn hQ (congrArg Subtype.val h))

theorem modifiedWeylGroupHom_surjective : Surjective (modifiedWeylGroupHom P Q n hn hQ) := by
  rintro ⟨g, hg⟩
  induction hg using RootPairing.weylGroup.induction with
  | mem i => exact ⟨RootPairing.weylGroup.ofIdx P i, modifiedWeylGroupHom_ofIdx P Q n hn hQ i⟩
  | one => exact ⟨1, map_one _⟩
  | mul x y hx hy h₁ h₂ =>
    obtain ⟨w, hw⟩ := h₁
    obtain ⟨v, hv⟩ := h₂
    exact ⟨w * v, by rw [map_mul, hw, hv]; rfl⟩

/-- The Weyl group of the modified root datum is isomorphic to the Weyl group of the original
root datum, through restriction of the cocharacter action to the congruence lattice. -/
def modifiedWeylGroupEquiv :
    P.weylGroup ≃* (modifiedRootDatum P Q n hn hQ).weylGroup :=
  MulEquiv.ofBijective (modifiedWeylGroupHom P Q n hn hQ)
    ⟨modifiedWeylGroupHom_injective P Q n hn hQ, modifiedWeylGroupHom_surjective P Q n hn hQ⟩

/-- The isomorphism of Weyl groups sends each generating reflection to the reflection of the
modified root datum at the same index. -/
theorem modifiedWeylGroupEquiv_ofIdx (i : ι) :
    modifiedWeylGroupEquiv P Q n hn hQ (RootPairing.weylGroup.ofIdx P i) =
      RootPairing.weylGroup.ofIdx (modifiedRootDatum P Q n hn hQ) i :=
  modifiedWeylGroupHom_ofIdx P Q n hn hQ i

/-- The isomorphism of Weyl groups identifies the cocharacter actions through the inclusion of
the congruence lattice. -/
theorem congruenceLatticeInclusion_modifiedWeylGroupEquiv (w : P.weylGroup)
    (y : congruenceLattice Q.polarBilin n) :
    congruenceLatticeInclusion Q.polarBilin n
        ((modifiedWeylGroupEquiv P Q n hn hQ w).1.coweightEquiv y) =
      w.1.coweightEquiv (congruenceLatticeInclusion Q.polarBilin n y) :=
  rfl

/-- The isomorphism of Weyl groups preserves the permutation action on root indices. -/
theorem indexEquiv_modifiedWeylGroupEquiv (w : P.weylGroup) :
    (modifiedWeylGroupEquiv P Q n hn hQ w).1.indexEquiv = w.1.indexEquiv :=
  rfl

end Langlands.Covering.Dual
