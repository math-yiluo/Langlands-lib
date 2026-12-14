import Langlands.Algebra.ArtinHasseCovector
import Langlands.Geometry.FormalGroup.DieudonneCovectorPrimitives
import Mathlib.RingTheory.Bialgebra.GroupLike

/-! # Group-like elements and fixed primitive covectors -/

noncomputable section

namespace Langlands.DieudonneCovectors

open WittCovector ArtinHasse
open scoped TensorProduct

universe u v

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  (a : ℤ_[p] →+* k)

local notation "V" => Full.verschiebung (k := k)
local notation "red" R:max => RingHom.comp (algebraMap k R) a

section Change

variable {R : Type v} {S : Type*} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [CharP R p] [CharP S p]

omit [CharP R p] [CharP S p] [CharP k p] [PerfectRing k p] in
theorem value_algHom (f : R →ₐ[k] S) {x : R} (hx : IsNilpotent x) :
    f (value (red R) x) = value (red S) (f x) := by
  have he : f.toRingHom.comp (red R) = red S := RingHom.ext fun t => f.commutes (a t)
  exact (map_value (red R) f.toRingHom hx).trans (by rw [he]; rfl)

theorem map_fixed {S : Type v} [CommRing S] [Algebra k S] [CharP S p] (f : R →ₐ[k] S) {x : Full p R} (hx : V x = x) :
    V (Full.map f x) = Full.map f x := by rw [← Full.map_verschiebung, hx]

end Change

variable {A : Type v} [CommRing A] [Bialgebra k A] [CharP A p]

private local instance tensorCharP : CharP (A ⊗[k] A) p := bialgebraCharP p k _

local notation "Δ" => Bialgebra.comulAlgHom k A
local notation "ι₁" => (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
local notation "ι₂" => (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A)

/-- The Artin–Hasse value of a fixed covector is group-like precisely for
primitive covectors. -/
theorem fixed_primitive_iff {x : Full p A} (hx : V x = x) :
    x ∈ primitives p k A ↔ IsGroupLikeElem k (value (red A) (x.coeff 0)) := by
  have hnil := nil_of_fixed hx
  have hmul : value (red (A ⊗[k] A)) ((Full.map ι₁ x + Full.map ι₂ x).coeff 0) =
      value (red A) (x.coeff 0) ⊗ₜ[k] value (red A) (x.coeff 0) := by
    rw [value_fixed_add _ (map_fixed ι₁ hx) (map_fixed ι₂ hx), Full.map_coeff, Full.map_coeff,
      ← value_algHom a ι₁ hnil, ← value_algHom a ι₂ hnil]
    simp [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul]
  constructor
  · intro hm
    constructor
    · change Bialgebra.counitAlgHom k A _ = _
      rw [value_algHom a (Bialgebra.counitAlgHom k A) hnil,
        counit_coeff_eq_zero p k (A := A) ⟨x,hm⟩ 0, value_zero]
    · change Δ _ = _
      rw [value_algHom a _ hnil, ← Full.map_coeff, (mem_primitives_iff p k A).mp hm]
      exact hmul
  intro hg
  apply (mem_primitives_iff p k A).mpr
  apply fixed_ext (red (A ⊗[k] A)) (map_fixed Δ hx)
    (by rw [map_add, map_fixed ι₁ hx, map_fixed ι₂ hx])
  rw [hmul, Full.map_coeff, ← value_algHom a Δ hnil]
  exact hg.comul_eq_tmul_self

/-- The fixed primitive covector for a group-like element congruent to one
modulo the nilradical. -/
def groupLikePrimitive (u : GroupLike k A) (hu : IsNilpotent (u.val - 1)) : primitives p k A :=
  ⟨unitCovector (red A) u.val hu, by
    rw [fixed_primitive_iff a (unitCovector_fixed (k := k) _ hu), unitCovector_coeff,
      value_inverseValue]
    exact u.isGroupLikeElem_val⟩

@[simp] theorem groupLikePrimitive_fixed (u : GroupLike k A) (hu : IsNilpotent (u.val - 1)) :
    verschiebung p k A (groupLikePrimitive a u hu) = groupLikePrimitive a u hu := by
  exact Subtype.ext (unitCovector_fixed (k := k) _ hu)

@[simp] theorem groupLikePrimitive_value (u : GroupLike k A) (hu : IsNilpotent (u.val - 1)) :
    value (red A) ((groupLikePrimitive a u hu).val.coeff 0) = u.val :=
  value_inverseValue _ hu

theorem groupLikePrimitive_mul (u v : GroupLike k A) (hu : IsNilpotent (u.val - 1))
    (hv : IsNilpotent (v.val - 1)) (huv : IsNilpotent ((u*v).val - 1)) :
    groupLikePrimitive a (u*v) huv = groupLikePrimitive a u hu + groupLikePrimitive a v hv :=
  Subtype.ext (unitCovector_mul (red A) hu hv huv)

variable (hn : ∀ u : GroupLike k A, IsNilpotent (u.val - 1))
  {B : Type v} [CommRing B] [Algebra k B] [CharP B p]
  (g : primitives p k A →ₗ[WittVector p k] Full p B)
  (hv : ∀ x : primitives p k A, g (verschiebung p k A x) = Full.verschiebung (k := k) (g x))

include hv in
private theorem fixed_image (x : primitives p k A) (hx : verschiebung p k A x = x) :
    V (g x) = g x := (hv x).symm.trans (congrArg g hx)

/-- The character on group-like elements determined by an intertwiner. -/
def groupLikeCharacter (hn : ∀ u : GroupLike k A, IsNilpotent (u.val - 1))
    (g : primitives p k A →ₗ[WittVector p k] Full p B)
    (hv : ∀ x, g (verschiebung p k A x) = V (g x)) : GroupLike k A →* B where
  toFun u := value (red B) ((g (groupLikePrimitive a u (hn u))).coeff 0)
  map_mul' u v := by
    rw [groupLikePrimitive_mul a u v (hn u) (hn v), map_add]
    exact value_fixed_add _ (fixed_image g hv _ (groupLikePrimitive_fixed a u _))
      (fixed_image g hv _ (groupLikePrimitive_fixed a v _))
  map_one' := by
    have he := groupLikePrimitive_mul a 1 1 (hn 1) (hn 1) (hn (1*1))
    simp only [one_mul] at he
    have hz : groupLikePrimitive a 1 (hn 1) = 0 := add_left_cancel (he.symm.trans (add_zero _).symm)
    rw [hz, map_zero, Full.coeff_zero, value_zero]

theorem groupLikeCharacter_iff (f : A →ₐ[k] B) :
    (∀ u : GroupLike k A, f u.val = groupLikeCharacter a hn g hv u) ↔
    ∀ x : primitives p k A, verschiebung p k A x = x → Full.map f x.val = g x := by
  have he (u : GroupLike k A) :
      f u.val = value (red B) ((Full.map f (groupLikePrimitive a u (hn u)).val).coeff 0) := by
    have hx : V (groupLikePrimitive a u (hn u)).val = (groupLikePrimitive a u (hn u)).val :=
      unitCovector_fixed (k := k) _ _
    rw [Full.map_coeff, ← value_algHom a f (nil_of_fixed hx), groupLikePrimitive_value]
  constructor
  · intro h x hx
    have hx' : V x.val = x.val := congrArg Subtype.val hx
    let u : GroupLike k A := ⟨value (red A) (x.val.coeff 0), (fixed_primitive_iff a hx').mp x.2⟩
    have hu : groupLikePrimitive a u (hn u) = x := by
      apply Subtype.ext
      exact fixed_ext (red A) (unitCovector_fixed (k := k) _ _) hx'
        (groupLikePrimitive_value a u (hn u))
    apply fixed_ext (red B) (map_fixed f hx') (fixed_image g hv x hx)
    have eq := (he u).symm.trans (h u)
    change _ = value (red B) ((g (groupLikePrimitive a u (hn u))).coeff 0) at eq
    rwa [hu] at eq
  intro h u
  rw [he, h _ (groupLikePrimitive_fixed a u _)]
  rfl

end Langlands.DieudonneCovectors
