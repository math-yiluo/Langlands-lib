import Langlands.Endoscopy.Weighted.CutTori
import Langlands.Endoscopy.Weighted.IntegralLeviFaces
import Langlands.GroupScheme.SimplyConnected.CenterCharacterQuotient

/-! # Recognizing the fixed center inside a split torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Module
open scoped CategoryTheory.MonObj RealInnerProductSpace
namespace Langlands.Endoscopy.Weighted.InvariantCut.Characters
open Nonstandard GMFamily LogGerm

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 90000

variable {K : Type*} [Field K] {I : Type} [Fintype I]
  {Γ : Type*} [Group Γ] {D : BasedDatum.{0,0,0}} {σ : Γ →* D.datum.Aut}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (e : V ≃ₗ[ℝ] RealCocharacters D) {M : Set D.I}
  {C : ShiftCoordinates K I} {A : CommGroupScheme (Spec (CommRingCat.of K))}
  (hA : IsSplitTorus A.toGrp) {r : D.X ≃+ characterLattice A} {j : C.T.toGrp ⟶ A.toGrp}

/-- A closed subtorus in the Levi center fixed by the indicated action. -/
structure FixedSubtorus (σ : Γ →* D.datum.Aut) (M : Set D.I) (C : ShiftCoordinates K I)
    (r : D.X ≃+ characterLattice A) (j : C.T.toGrp ⟶ A.toGrp) : Prop where
  closed : IsClosedSubgroup j
  central : ∀ i ∈ M, characterLattice.comapHom j (r (D.datum.root i)) = 0
  fixed : ∀ g x, characterLattice.comapHom j (r ((σ g).weightEquiv x)) =
    characterLattice.comapHom j (r x)

/-- All invariant integral cocharacters killing the Levi roots pass through the subtorus. -/
def HasDirections (σ : Γ →* D.datum.Aut) (M : Set D.I) (C : ShiftCoordinates K I)
    (r : D.X ≃+ characterLattice A) (j : C.T.toGrp ⟶ A.toGrp) : Prop :=
  ∀ d : Direction σ, M ⊆ d.zeros → ∃ y : cocharacterLattice C.T, ∀ x,
    latticePairing C.T (characterLattice.comapHom j (r x)) y = d.z x

/-- Restriction through a torus map, in the given coordinates. -/
def torusRestriction (C : ShiftCoordinates K I) (r : D.X ≃+ characterLattice A)
    (j : C.T.toGrp ⟶ A.toGrp) : D.X →ₗ[ℤ] (I → ℤ) :=
  (C.coord.toAddMonoidHom.comp ((characterLattice.comapHom j).comp r.toAddMonoidHom)).toIntLinearMap

omit [Fintype I] in
private theorem torusRestriction_apply (x : D.X) :
    torusRestriction C r j x = C.coord (characterLattice.comapHom j (r x)) := rfl

namespace FixedSubtorus
variable (H : FixedSubtorus σ M C r j)
include H

omit [Fintype I] in
theorem vanishing (x : D.X) (hx : image e σ M x = 0) : torusRestriction C r j x = 0 := by
  funext i
  let d : Direction σ := {
    z := (LinearMap.proj i).comp (torusRestriction C r j)
    fixed := fun g z => congrFun (congrArg C.coord (H.fixed g z)) i }
  have hm : M ⊆ d.zeros := by
    intro k hk
    change torusRestriction C r j (D.datum.root k) i = 0
    rw [torusRestriction_apply, H.central k hk, map_zero]
    rfl
  have hd := (d.point_mem e).mpr hm
  have he := inner_image e σ M x ⟨d.point e, hd⟩
  change ⟪(image e σ M x).val, _⟫ = e (d.point e).val (ratMap D.X x) at he
  rw [hx, Submodule.coe_zero, inner_zero_left, d.point_apply] at he
  exact Int.cast_eq_zero.mp he.symm

omit [Fintype I] in
include hA in
theorem onto : Function.Surjective (torusRestriction C r j) := by
  have hs : Function.Surjective (characterLattice.comapHom j) :=
    characterLattice.precompose_surjective_of_closedSubgroup_splitTorus
      (Additive.ofMul j : C.T ⟶ A) hA H.closed
  exact C.coord.surjective.comp (hs.comp r.surjective)

/-- The map of integral lattices given by restriction to this subtorus. -/
def restriction : lattice e σ M →ₗ[ℤ] (I → ℤ) :=
  (restrict e σ M).rangeRestrict.liftOfSurjective (restrict e σ M).surjective_rangeRestrict
    ⟨torusRestriction C r j, fun x hx => H.vanishing e x hx⟩

omit [Fintype I] in
theorem restriction_image (x : D.X) : H.restriction e (image e σ M x) = torusRestriction C r j x :=
  LinearMap.equivOfSurjective_apply (g := torusRestriction C r j)
    (restrict e σ M).surjective_rangeRestrict (fun z hz => H.vanishing e z hz) (m := x)

end FixedSubtorus

omit [Fintype I] in
theorem HasDirections.detects (H : HasDirections σ M C r j) (x : D.X)
    (hx : torusRestriction C r j x = 0) : image e σ M x = 0 := by
  have hz : characterLattice.comapHom j (r x) = 0 := C.coord.map_eq_zero_iff.mp hx
  by_contra hn
  let b := (basis e σ M).2
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp (b.repr.map_ne_zero_iff.mpr hn)
  let d : Direction σ := {
    z := (b.coord i).comp (restrict e σ M).rangeRestrict
    fixed := by
      intro g y
      apply congrArg (b.coord i)
      apply Subtype.ext
      apply ext_inner_right ℝ
      intro v
      change ⟪(image e σ M ((σ g).weightEquiv y)).val, v⟫ = ⟪(image e σ M y).val, v⟫
      rw [inner_image, inner_image]
      exact v.val.property.2 g (ratMap D.X y) }
  have hm : M ⊆ d.zeros := by
    intro k hk
    have h : image e σ M (D.datum.root k) = 0 := by
      apply Subtype.ext
      apply ext_inner_right ℝ
      intro v
      rw [inner_image, Submodule.coe_zero, inner_zero_left]
      exact (show v.val.val ∈ fixedFlat e σ M from v.property).1 _ ⟨k, hk, rfl⟩
    change b.coord i (image e σ M (D.datum.root k)) = 0
    rw [h, map_zero]
  obtain ⟨y, hy⟩ := H d hm
  apply hi
  change d.z x = 0
  rw [← hy, hz, map_zero]
  rfl

namespace FixedSubtorus
variable (H : FixedSubtorus σ M C r j)
  (hk : ∀ x, torusRestriction C r j x = 0 → image e σ M x = 0)
include H hk

omit [Fintype I] in
include hA in
theorem bijective : Function.Bijective (H.restriction e) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨x, rfl⟩ := (restrict e σ M).surjective_rangeRestrict a
    exact hk x ((H.restriction_image e x).symm.trans ha)
  · intro v
    obtain ⟨x, rfl⟩ := H.onto hA v
    exact ⟨image e σ M x, H.restriction_image e x⟩

/-- Basis read off from the inclusion and the coordinates of the small torus. -/
def centerBasis : Basis I ℤ (lattice e σ M) :=
  Basis.ofEquivFun (LinearEquiv.ofBijective (H.restriction e) (H.bijective e hA hk))

theorem eq_centerMap : j = centerMap e (H.centerBasis e hA hk) C hA r := by
  suffices (Additive.ofMul j : C.T ⟶ A) = Additive.ofMul
      (centerMap e (H.centerBasis e hA hk) C hA r) from congrArg Additive.toMul this
  apply hA.hom_ext_of_characters
  intro χ
  obtain ⟨x, rfl⟩ := r.surjective χ
  change characterLattice.comapHom j (r x) = characterLattice.comapHom
    (centerMap e (H.centerBasis e hA hk) C hA r) (r x)
  apply C.coord.injective
  rw [centerMap_pull, ← torusRestriction_apply, ← H.restriction_image e]
  funext i
  rw [centerBasis, Basis.ofEquivFun_repr_apply]
  rfl

end FixedSubtorus

variable (b : Basis I ℤ (lattice e σ M)) (C r)

theorem centerMap_fixedSubtorus : FixedSubtorus σ M C r (centerMap e b C hA r) where
  closed := centerMap_closed e b C hA r
  central := centerMap_zero e b C hA r
  fixed := by
    intro g x
    apply C.coord.injective
    rw [centerMap_pull, centerMap_pull]
    suffices image e σ M ((σ g).weightEquiv x) = image e σ M x by rw [this]
    apply Subtype.ext
    apply ext_inner_right ℝ
    intro v
    rw [inner_image, inner_image]
    exact v.val.property.2 g (ratMap D.X x)

theorem centerMap_hasDirections : HasDirections σ M C r (centerMap e b C hA r) := by
  intro d hd
  let P := (characterLattice.comapHom (centerMap e b C hA r)).toIntLinearMap.comp
    r.toIntLinearEquiv.toLinearMap
  have hs : Function.Surjective P := (centerMap_surjective e b C hA r).comp r.surjective
  have hk : LinearMap.ker P ≤ LinearMap.ker d.z := by
    intro x hx
    have h : characterLattice.comapHom (centerMap e b C hA r) (r x) = 0 := hx
    have he := centerMap_pull e b C hA r x
    rw [h, map_zero C.coord] at he
    have hz : image e σ M x = 0 := b.repr.map_eq_zero_iff.mp (DFunLike.ext _ _ (congrFun he.symm))
    have hh := inner_image e σ M x ⟨d.point e, (d.point_mem e).mpr hd⟩
    change ⟪(image e σ M x).val, _⟫ = e (d.point e).val (ratMap D.X x) at hh
    rw [hz, Submodule.coe_zero, inner_zero_left, d.point_apply] at hh
    exact Int.cast_eq_zero.mp hh.symm
  have hp : (latticePairing C.T).IsPerfPair := by
    obtain ⟨J, _, ⟨u⟩⟩ := C.split
    exact latticePairing_isPerfPair_of_split (CommGroupScheme.isoOfGroupIso u)
  let l := P.liftOfSurjective hs ⟨d.z, hk⟩
  refine ⟨(latticePairing C.T).flip.toPerfPair.symm l, fun x => ?_⟩
  change (latticePairing C.T).flip.toPerfPair ((latticePairing C.T).flip.toPerfPair.symm l)
    (P x) = d.z x
  rw [LinearEquiv.apply_symm_apply]
  exact LinearMap.equivOfSurjective_apply (g := d.z) hs hk (m := x)

omit [Fintype I] in
theorem centerMap_injective :
    Function.Injective fun c : Basis I ℤ (lattice e σ M) => centerMap e c C hA r := by
  intro a b hab
  apply Basis.eq_ofRepr_eq_repr
  intro v i
  obtain ⟨x, rfl⟩ := (restrict e σ M).surjective_rangeRestrict v
  have h := centerMap_pull e a C hA r x
  change centerMap e a C hA r = centerMap e b C hA r at hab
  rw [hab, centerMap_pull] at h
  exact congrFun h.symm i

variable {C r}

theorem existsUnique_centerMap_iff :
    (∃! b : Basis I ℤ (lattice e σ M), j = centerMap e b C hA r) ↔
    FixedSubtorus σ M C r j ∧ HasDirections σ M C r j := by
  constructor
  · rintro ⟨b, rfl, -⟩
    exact ⟨centerMap_fixedSubtorus e C hA r b, centerMap_hasDirections e C hA r b⟩
  · rintro ⟨H, h⟩
    have he := H.eq_centerMap e hA (h.detects e)
    exact ⟨_, he, fun _ hc => centerMap_injective e C hA r (hc.symm.trans he)⟩

end Langlands.Endoscopy.Weighted.InvariantCut.Characters
