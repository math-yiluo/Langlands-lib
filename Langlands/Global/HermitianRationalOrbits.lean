import Langlands.Global.HermitianFrameReflection
import Langlands.Global.HermitianFrameLattice

/-! # Rational unitary orbits of nonzero Hermitian triples -/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura
open scoped Classical

namespace Langlands.Global.WeilSiegel

variable {B : Type} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B)
    (a : rationalLevels σ)
local notation "V" => (B × B × B)
local notation "U" => frameUnitary σ (a : B)

/-- The nonzero rational triples on a specified Hermitian level. -/
def rationalFrameFiber (i : rationalLevels σ) :=
  {x : V // x ≠ 0 ∧ framePair σ a x x = (i : B)}

instance [Module.Finite ℚ B] (i : rationalLevels σ) : Countable (rationalFrameFiber σ a i) := by
  let : Countable B := (Module.finBasis ℚ B).equivFun.injective.countable
  unfold rationalFrameFiber
  infer_instance

private theorem rationalFrameFiber_ext {p q : Σ i, rationalFrameFiber σ a i}
    (h : p.2.val = q.2.val) : p = q := by
  rcases p with ⟨i,x,hx,he⟩
  rcases q with ⟨j,y,hy,hf⟩
  change x = y at h
  subst y
  have hij : i = j := Subtype.ext (he.symm.trans hf)
  subst j
  rfl

/-- Group the punctured diagonal lattice by its rational values. -/
def rationalFrameFiberEquiv : (Σ i, rationalFrameFiber σ a i) ≃ {γ : frameLattice B // γ ≠ 0} where
  toFun p := ⟨frameLatticeEquiv p.2.val,
    (map_ne_zero_iff frameLatticeEquiv frameLatticeEquiv.injective).mpr p.2.property.1⟩
  invFun γ :=
    let x := frameLatticeEquiv.symm γ.val
    let i : rationalLevels σ := ⟨framePair σ a x x,
      sub_eq_zero.mpr (framePair_swap σ a (sub_eq_zero.mp a.property) x x)⟩
    ⟨i, x, (map_ne_zero_iff frameLatticeEquiv.symm frameLatticeEquiv.symm.injective).mpr γ.property,
      rfl⟩
  left_inv := by
    intro p
    exact rationalFrameFiber_ext σ a (frameLatticeEquiv.symm_apply_apply p.2.val)
  right_inv γ := Subtype.ext (frameLatticeEquiv.apply_symm_apply γ.val)

variable [Nontrivial B]

/-- Use the first basis vector at the coefficient level and a vector in the
hyperbolic plane at all other levels. -/
def frameRepresentative (i : rationalLevels σ) : rationalFrameFiber σ a i := by
  by_cases h : i = a
  · exact ⟨(1,0,0), by simp, by simp [framePair, h]⟩
  · refine ⟨(0,1,(2 : ℚ)⁻¹ • (i : B)), by simp, ?_⟩
    have hi : σ i = i := sub_eq_zero.mp i.property
    simp only [framePair, σ.apply_smul, hi, σ.apply_zero, σ.apply_one, zero_mul, one_mul,
      mul_one, zero_add]
    rw [← smul_add, ← two_smul ℚ, inv_smul_smul₀ two_ne_zero]

theorem frameRepresentative_coeff : (frameRepresentative σ a a).val = (1,0,0) := by
  simp [frameRepresentative]

theorem frameRepresentative_zero (ha : IsUnit (a : B)) :
    (frameRepresentative σ a 0).val = (0,1,0) := by
  have h : (0 : rationalLevels σ) ≠ a := fun e => ha.ne_zero (congrArg Subtype.val e.symm)
  simp [frameRepresentative, h]

/-- Stabilizer of the chosen rational representative. -/
def frameStabilizer (i : rationalLevels σ) : Subgroup U where
  carrier := {g | g.val (frameRepresentative σ a i).val = (frameRepresentative σ a i).val}
  one_mem' := rfl
  mul_mem' {g _k} hg hk := (congrArg g.val hk).trans hg
  inv_mem' {g} hg := g.val.symm_apply_eq.mpr (Eq.symm hg)

variable (ha : IsUnit (a : B)) (hdiv : ∀ t : B, t ≠ 0 → IsUnit t)
    (i : rationalLevels σ)

include ha hdiv in
private theorem exists_frameTransport (x : rationalFrameFiber σ a i) :
    ∃ g : U, g.val x.val = (frameRepresentative σ a i).val :=
  exists_frameUnitary σ a hdiv (sub_eq_zero.mp a.property) ha _ _ x.property.1
    (frameRepresentative σ a i).property.1 (x.property.2.trans (frameRepresentative σ a i).property.2.symm)

/-- A representative of the left stabilizer coset associated to a point on the level. -/
def frameTransport (x : rationalFrameFiber σ a i) : U :=
  (exists_frameTransport σ a ha hdiv i x).choose

theorem frameTransport_inv (x : rationalFrameFiber σ a i) :
    (frameTransport σ a ha hdiv i x).val.symm (frameRepresentative σ a i).val = x.val :=
  (frameTransport σ a ha hdiv i x).val.symm_apply_eq.mpr (exists_frameTransport σ a ha hdiv i x).choose_spec.symm

/-- Each rational isometry is in exactly one of these stabilizer cosets. -/
theorem existsUnique_frameTransport (g : U) :
    ∃! x : rationalFrameFiber σ a i, g * (frameTransport σ a ha hdiv i x)⁻¹ ∈ frameStabilizer σ a i := by
  let v := frameRepresentative σ a i
  have he (x : rationalFrameFiber σ a i) :
      g * (frameTransport σ a ha hdiv i x)⁻¹ ∈ frameStabilizer σ a i ↔ x.val = g.val.symm v.val := by
    change g.val ((frameTransport σ a ha hdiv i x).val.symm (frameRepresentative σ a i).val) = v.val ↔ _
    rw [frameTransport_inv, LinearEquiv.eq_symm_apply]
  have hv : g.val.symm v.val ≠ 0 := (map_ne_zero_iff g.val.symm g.val.symm.injective).mpr v.property.1
  have hi : framePair σ a (g.val.symm v.val) (g.val.symm v.val) = (i : B) :=
    ((g⁻¹ : U).property v.val v.val).trans v.property.2
  exact ⟨⟨_,hv,hi⟩, (he _).mpr rfl, fun x hx => Subtype.ext ((he x).mp hx)⟩

/-- Transport the coset parametrization through an injective homomorphism. -/
theorem existsUnique_frameTransport_map {G : Type*} [Group G] (j : U →* G)
    (hj : Function.Injective j) (g : G) (hg : g ∈ j.range) :
    ∃! x : rationalFrameFiber σ a i, g * (j (frameTransport σ a ha hdiv i x))⁻¹ ∈
      (frameStabilizer σ a i).map j := by
  obtain ⟨k,rfl⟩ := hg
  simp only [← map_inv, ← map_mul, Subgroup.mem_map, hj.eq_iff, exists_eq_right]
  exact existsUnique_frameTransport σ a ha hdiv i k

end Langlands.Global.WeilSiegel
