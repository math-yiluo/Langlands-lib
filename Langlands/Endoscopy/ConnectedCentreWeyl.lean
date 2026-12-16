import Langlands.Endoscopy.ConnectedCentreDatum
import Langlands.LinearAlgebra.DominantTriangularInvariants
import Mathlib.RepresentationTheory.Coinvariants

/-! # Weyl actions for the connected-centre embedding -/

noncomputable section

namespace Langlands.Endoscopy.ConnectedCentreDatum

open Nonstandard Function Langlands.LinearAlgebra.DominantTriangular

universe u v t

section Permutations

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] [Finite ι]
  (P : RootDatum ι M N)

theorem weylGroupToPerm_injective : Injective P.weylGroupToPerm := by
  apply (injective_iff_map_eq_one _).mpr
  intro s hs
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective P
  rw [Subgroup.coe_one, map_one]
  change s.val.weightEquiv = 1
  apply eq_one_of_mem_reflectionGroup (P := P)
  · unfold reflectionGroup
    rw [← RootPairing.range_weylGroup_weightHom]
    exact ⟨s, rfl⟩
  · intro i
    exact (P.weylGroup_apply_root s i).trans (by rw [hs]; rfl)

/-- Identify the Weyl group with its action on the finite root set. -/
def permEquiv : P.weylGroup ≃* Subgroup.closure (Set.range P.reflectionPerm) :=
  (MulEquiv.ofBijective P.weylGroupToPerm.rangeRestrict
    ⟨fun _ _ h => weylGroupToPerm_injective P (congrArg Subtype.val h),
      P.weylGroupToPerm.rangeRestrict_surjective⟩).trans
        (MulEquiv.subgroupCongr P.range_weylGroupToPerm)

end Permutations

variable (D : BasedDatum.{u,v,v})

/-- The original and auxiliary Weyl groups have the same reflection permutations. -/
def weylEquiv : D.datum.weylGroup ≃* (datum D).weylGroup :=
  (permEquiv D.datum).trans (permEquiv (datum D)).symm

@[simp] theorem weylEquiv_ofIdx (i : D.I) :
    weylEquiv D (RootPairing.weylGroup.ofIdx D.datum i) =
      RootPairing.weylGroup.ofIdx (datum D) i := by
  apply (permEquiv (datum D)).symm_apply_eq.mpr
  exact Subtype.ext rfl

@[elab_as_elim] private theorem weyl_induction {P : D.datum.weylGroup → Prop}
    (mem : ∀ i, P (RootPairing.weylGroup.ofIdx D.datum i)) (one : P 1)
    (mul : ∀ a b, P a → P b → P (a * b)) (s : D.datum.weylGroup) : P s :=
  RootPairing.weylGroup.induction D.datum (pred := fun a ha => P ⟨a, ha⟩)
    mem one (fun a b ha hb => mul ⟨a, ha⟩ ⟨b, hb⟩) s.property

theorem restrict_weyl (s : D.datum.weylGroup) (x : X D) :
    restrict D (weylEquiv D s • x) = s • restrict D x := by
  induction s using weyl_induction D generalizing x with
  | mem i =>
    rw [weylEquiv_ofIdx]
    change restrict D ((datum D).reflection i x) = D.datum.reflection i (restrict D x)
    rw [RootPairing.reflection_apply, RootPairing.reflection_apply, map_sub, map_smul]
    change restrict D x - _ • restrict D (root D i) = _
    rw [restrict_root]
    rfl
  | one => rw [map_one, one_smul, one_smul]
  | mul a b ha hb => rw [map_mul, mul_smul, ha, hb, mul_smul]

theorem snd_weyl (s : D.datum.weylGroup) (x : X D) :
    (weylEquiv D s • x).2 = x.2 := by
  induction s using weyl_induction D generalizing x with
  | mem i =>
    rw [weylEquiv_ofIdx]
    change ((datum D).reflection i x).2 = x.2
    rw [RootPairing.reflection_apply]
    change x.2 - (_ : ℤ) • (0 : D.X) = x.2
    rw [smul_zero, sub_zero]
  | one => rw [map_one, one_smul]
  | mul a b ha hb => rw [map_mul, mul_smul, ha, hb]

theorem embed_weyl (s : D.datum.weylGroup) (y : D.Y) :
    embed D (s.val.coweightEquiv y) = (weylEquiv D s).val.coweightEquiv (embed D y) := by
  apply LinearMap.ext
  intro x
  change D.datum.toLinearMap (restrict D x) (s.val.coweightEquiv y) =
    (datum D).toLinearMap x ((weylEquiv D s).val.coweightEquiv (embed D y))
  rw [← s.val.toLinearMap_weightEquiv, ← (weylEquiv D s).val.toLinearMap_weightEquiv]
  change D.datum.toLinearMap (s • restrict D x) y =
    D.datum.toLinearMap (restrict D (weylEquiv D s • x)) y
  rw [restrict_weyl]

variable {I : Type t} [Group I] (w : I →* D.datum.weylGroup)

/-- The left action on cocharacters given by the inverse Weyl element. -/
def cocharacterRep : Representation ℤ I D.Y where
  toFun g := ((w g)⁻¹).val.coweightEquiv.toLinearMap
  map_one' := by
    rw [map_one, inv_one]
    apply LinearMap.ext
    intro y
    rfl
  map_mul' g h := by
    rw [map_mul, mul_inv_rev]
    apply LinearMap.ext
    intro y
    rfl

/-- Transport a Weyl-valued homomorphism to the auxiliary datum. -/
def auxiliaryWeyl : I →* (auxiliary D).datum.weylGroup := (weylEquiv D).toMonoidHom.comp w

/-- The cocharacter inclusion with the two compatible left actions. -/
def intertwiner : (cocharacterRep D w).IntertwiningMap
    (cocharacterRep (auxiliary D) (auxiliaryWeyl D w)) where
  toLinearMap := embed D
  isIntertwining' g := by
    apply LinearMap.ext
    intro y
    change embed D (((w g)⁻¹).val.coweightEquiv y) =
      ((weylEquiv D (w g))⁻¹).val.coweightEquiv (embed D y)
    rw [embed_weyl, map_inv]

theorem intertwiner_injective : Injective (intertwiner D w) := embed_injective D

@[simp] theorem intertwiner_coroot (i : D.I) :
    intertwiner D w (D.datum.coroot i) = (auxiliary D).datum.coroot i := rfl

/-- The map on cocharacter coinvariants for the auxiliary extension. -/
def coinvariantMap : (cocharacterRep D w).Coinvariants →ₗ[ℤ]
    (cocharacterRep (auxiliary D) (auxiliaryWeyl D w)).Coinvariants :=
  Representation.Coinvariants.map _ _ (intertwiner D w)

@[simp] theorem coinvariantMap_mk (y : D.Y) :
    coinvariantMap D w (Representation.Coinvariants.mk (cocharacterRep D w) y) =
      Representation.Coinvariants.mk (cocharacterRep (auxiliary D) (auxiliaryWeyl D w))
        (embed D y) := rfl

end Langlands.Endoscopy.ConnectedCentreDatum
