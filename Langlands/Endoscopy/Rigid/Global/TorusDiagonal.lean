import Langlands.Endoscopy.Rigid.Global.TorusObstruction
import Langlands.Endoscopy.Rigid.Pairing
import Mathlib.Algebra.BigOperators.Finprod

/-! # The diagonal and the product of local rigid torus pairings -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois CocharacterData Multiplicative
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

variable {F : Type u} [Field F] [NumberField F] (ιF : PlaceEmbeddings F (AlgebraicClosure F))
  {W : LocalExtensions F} (hW : W.IsCanonical) {X : TorusObject F} (hX : IsTorusPair X)
  (v : Place F)

local notation "K" => AlgebraicClosure F
local notation "M" => AlgebraicClosure (Completion v)
local notation "C" => torusCoefficients K X.q
local notation "P" => absoluteSystem ιF
local notation "e" => completionLattice ιF v hX.global.isTorus_bar
local notation "j" => Submodule.quotEquivOfEq _ _ (torusCoefficients_full K X.q)

/-- The full local quotient in global lattice coordinates, before taking torsion. -/
def completedTorusPlus : (C).LocalPlus ((P).dot v) ≃ₗ[ℤ] YbarPlus («K» := M) (completedPair X v).q :=
  Submodule.Quotient.equiv _ _ e (completionLattice_augmentation ιF v X.q hX.global.isTorus
    hX.global.isTorus_bar)

/-- Enlarge the augmentation subgroup from the chosen decomposition group to the
absolute Galois group. -/
def torusPlusProjection : YbarPlus («K» := M) (completedPair X v).q →ₗ[ℤ] YbarPlus («K» := K) X.q :=
  (j).toLinearMap.comp (((C).toFull ((P).dot v)).comp (completedTorusPlus ιF hX v).symm.toLinearMap)

theorem torusPlusProjection_apply (x : (C).LocalPlus ((P).dot v)) :
    torusPlusProjection ιF hX v (completedTorusPlus ιF hX v x) =
      (j) ((C).toFull ((P).dot v) x) := by
  unfold torusPlusProjection
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

theorem torusPlusProjection_mk (y : Ylat F K X.Sbar) :
    torusPlusProjection ιF hX v (Submodule.Quotient.mk (e y)) = Submodule.Quotient.mk y := by
  change torusPlusProjection ιF hX v (completedTorusPlus ιF hX v
    (((C).augmentationAt ((P).dot v)).mkQ y)) = _
  rw [torusPlusProjection_apply, toFull_mk]
  rfl

/-- The diagonal on plus groups for a torus and a finite subgroup. -/
def torusDiagonal : TorusDualPlus («K» := K) X →* TorusDualPlus («K» := M) (completedPair X v) where
  toFun s := s.comp (torusPlusProjection ιF hX v).toAddMonoidHom.toMultiplicative
  map_one' := rfl
  map_mul' _ _ := rfl

theorem torusDiagonal_mk (s : TorusDualPlus («K» := K) X) (y : Ylat F K X.Sbar) :
    torusDiagonal ιF hX v s (ofAdd (Submodule.Quotient.mk (e y))) =
      s (ofAdd (Submodule.Quotient.mk y)) := by
  change s (ofAdd (torusPlusProjection ιF hX v (Submodule.Quotient.mk (e y)))) = _
  rw [torusPlusProjection_mk]

/-- Use the local invariant and the local Tate–Nakayama family at the completion. -/
def torusPlacePairing (x : Rigid.SchemeRigidH1 (W v) (atCompletion v X.z))
    (s : TorusDualPlus («K» := M) (completedPair X v)) : ℂˣ :=
  torusPairing (localTorusFamily hW v) (completedPair X v) (hX.local v) x s

theorem torusPlacePairing_equiv (x : (C).LocalTor ((P).dot v))
    (s : TorusDualPlus («K» := M) (completedPair X v)) :
    torusPlacePairing hW hX v (localTorusEquiv ιF hW v hX x).toMul s =
      s (ofAdd (completedTorusPlus ιF hX v x.val)) := by
  let f := localTorusFamily hW v (completedPair X v) (hX.local v)
  let y := completionPlusEquiv ιF v X.q hX.global.isTorus hX.global.isTorus_bar x
  change s (ofAdd (f.symm (f y)).val) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem torusPlacePairing_diagonal (x : (C).LocalTor ((P).dot v))
    (s : TorusDualPlus («K» := K) X) :
    torusPlacePairing hW hX v (localTorusEquiv ιF hW v hX x).toMul (torusDiagonal ιF hX v s) =
      s (ofAdd ((j) ((C).toFull ((P).dot v) x.val))) := by
  rw [torusPlacePairing_equiv]
  change s (ofAdd (torusPlusProjection ιF hX v (completedTorusPlus ιF hX v x.val))) = _
  rw [torusPlusProjection_apply]

private theorem map_lattice_sum {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A ≃ₗ[ℤ] B) {J : Type*} (S : Finset J) (g : J → A) :
    f (∑ i ∈ S, g i) = ∑ i ∈ S, f (g i) := map_sum f g S

/-- The family may be any finitely supported collection of local rigid classes. -/
theorem torusPlacePairing_product (x : DirectSum (Place F) (LocalTorusClasses W X))
    (s : TorusDualPlus («K» := K) X) :
    (∏ᶠ w, torusPlacePairing hW hX w (x w).toMul (torusDiagonal ιF hX w s)) =
      s (ofAdd (torusObstruction ιF hW hX x).val) := by
  classical
  obtain ⟨y, rfl⟩ := (torusSumEquiv ιF hW hX).surjective x
  simp only [torusSumEquiv_apply, torusPlacePairing_diagonal, torusObstruction_sumEquiv]
  have hs : ∀ w ∉ y.support, y w = 0 := fun w hw =>
    Classical.byContradiction fun hn => hw (DFinsupp.mem_support_iff.mpr hn)
  change _ = s (ofAdd ((j) ((P).sumMap C y).val))
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := y.support) (by
    intro w hw
    by_contra hn
    apply hw
    dsimp only
    rw [hs w hn, Submodule.coe_zero, LinearMap.map_zero, LinearEquiv.map_zero,
      ofAdd_zero, map_one]),
    PlaceSystem.sumMap_eq _ _ _ y.support hs, map_lattice_sum, ofAdd_sum, map_prod]

variable {ιF} {E : PExtension ιF} {I : TorusFamily E} (hi : I.Localizes)
  (L : ∀ w, LocalizingMap w E (W w))

include hi in
theorem TorusFamily.Localizes.pairing_product (x : SchemeRigidH1 X.z E)
    (s : TorusDualPlus («K» := K) X) :
    (∏ᶠ w, torusPlacePairing hW hX w (schemeLocalization X.z (L w) x)
      (torusDiagonal ιF hX w s)) = 1 := by
  have hp := torusPlacePairing_product ιF hW hX (I.total hW hX (Additive.ofMul x)) s
  rw [I.obstruction_total hW hX, Submodule.coe_zero, ofAdd_zero, map_one] at hp
  simp only [hi.total_apply hW hX L x] at hp
  exact hp

include hi in
theorem TorusFamily.Localizes.pairing_finite (x : SchemeRigidH1 X.z E)
    (s : ∀ w, TorusDualPlus («K» := AlgebraicClosure (Completion w)) (completedPair X w)) :
    {w | torusPlacePairing hW hX w (schemeLocalization X.z (L w) x) (s w) ≠ 1}.Finite := by
  refine (hi.finite_support hW hX L x).subset fun w hw he => hw ?_
  have h0 := torusPlacePairing_equiv ιF hW hX w 0 (s w)
  rw [AddEquiv.map_zero, Submodule.coe_zero, LinearEquiv.map_zero, ofAdd_zero, map_one] at h0
  rw [he]
  exact h0

end Langlands.Endoscopy.Rigid.Global
