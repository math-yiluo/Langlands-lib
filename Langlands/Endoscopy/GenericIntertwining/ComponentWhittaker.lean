import Langlands.Endoscopy.Outer.WhittakerTraceStatement
import Langlands.Endoscopy.Tempered.CliffordRestrictionStatement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Whittaker functionals on two conjugate summands -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Whittaker

universe g v w

variable {G : Type g} [Group G] {H U : Subgroup G} {ε : G} {χ : U →* ℂˣ}
  {V : Type v} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
  {W : Type w} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ H W}

/-- Whittaker functionals for the same datum viewed inside the subgroup. -/
abbrev componentSpace (hU : U ≤ H) (χ : U →* ℂˣ) (σ : Representation ℂ H W) :=
  functionals (U.subgroupOf H) (χ.comp (Subgroup.subgroupOfEquivOfLe hU).toMonoidHom) σ

/-- Passing to the subgroup changes neither the dual space nor equivariance. -/
theorem componentSpace_restrict (hU : U ≤ H) (χ : U →* ℂˣ) (ρ : Representation ℂ G V) :
    componentSpace hU χ (ρ.comp H.subtype) = functionals U χ ρ := by
  ext ℓ
  constructor
  · intro h u
    exact h ((Subgroup.subgroupOfEquivOfLe hU).symm u)
  · intro h u
    exact h (Subgroup.subgroupOfEquivOfLe hU u)

namespace Component

variable (hU : U ≤ H) (hχ : Outer.Preserves ε U χ)
  (j : σ.IntertwiningMap (ρ.comp H.subtype))

/-- Restrict a functional along the inclusion of one summand. -/
def restrict (hU : U ≤ H) (χ : U →* ℂˣ) (j : σ.IntertwiningMap (ρ.comp H.subtype)) :
    functionals U χ ρ →ₗ[ℂ] componentSpace hU χ σ where
  toFun ℓ := ⟨ℓ.val.comp j.toLinearMap, by
    intro u x
    change ℓ.val (j (σ u.val x)) = _
    rw [j.isIntertwining]
    exact ℓ.property (Subgroup.subgroupOfEquivOfLe hU u) (j x)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coordinates on the original summand and its translate. -/
def pair : functionals U χ ρ →ₗ[ℂ] componentSpace hU χ σ × componentSpace hU χ σ :=
  (restrict hU χ j).prod ((restrict hU χ j).comp (Outer.pullback hχ ρ))

theorem pair_apply (ℓ : functionals U χ ρ) (x y : W) :
    ℓ.val (j x + ρ ε (j y)) =
      (pair hU hχ j ℓ).1.val x + (pair hU hχ j ℓ).2.val y :=
  map_add ℓ.val _ _

theorem pair_pullback (hε : ε * ε = 1) (ℓ : functionals U χ ρ) :
    pair hU hχ j (Outer.pullback hχ ρ ℓ) = (pair hU hχ j ℓ).swap := by
  refine Prod.ext rfl ?_
  apply Subtype.ext
  ext x
  change ℓ.val (ρ ε (ρ ε (j x))) = ℓ.val (j x)
  rw [← Module.End.mul_apply, ← map_mul, hε, map_one, Module.End.one_apply]

variable {j} (hj : Tempered.ConjugatePieces H ε ρ σ j)

include hj in
theorem pair_injective : Function.Injective (pair hU hχ j) := by
  intro ℓ m h
  apply Subtype.ext
  ext v
  obtain ⟨⟨x, y⟩, rfl⟩ := hj.2 v
  change ℓ.val (j x + ρ ε (j y)) = m.val (j x + ρ ε (j y))
  rw [pair_apply hU hχ j, pair_apply hU hχ j m, h]

include hj in
theorem pair_surjective (hε : ε * ε = 1) : Function.Surjective (pair hU hχ j) := by
  rintro ⟨a, b⟩
  let e := LinearEquiv.ofBijective _ hj
  let ℓ := (a.val.coprod b.val).comp e.symm.toLinearMap
  have he (x y : W) : ℓ (j x + ρ ε (j y)) = a.val x + b.val y := by
    change a.val.coprod b.val (e.symm (e (x,y))) = _
    rw [e.symm_apply_apply]
    rfl
  have hi (u : U) (x : W) : ρ u.val (j x) = j (σ ⟨u.val, hU u.property⟩ x) := by
    rw [j.isIntertwining]
    rfl
  have hm : ℓ ∈ functionals U χ ρ := by
    intro u z
    obtain ⟨⟨x, y⟩, rfl⟩ := hj.2 z
    obtain ⟨v, hv, hc⟩ := hχ u
    have huv : u.val * ε = ε * v.val := by
      apply mul_left_cancel (a := ε)
      rw [← mul_assoc, hv, mul_assoc, hε, mul_one, ← mul_assoc, hε, one_mul]
    change ℓ (ρ u.val (j x + ρ ε (j y))) = (χ u : ℂ) * ℓ (j x + ρ ε (j y))
    rw [map_add, hi, ← Module.End.mul_apply, ← map_mul, huv, map_mul, Module.End.mul_apply,
      hi v, he, he, mul_add]
    have ha : a.val (σ ⟨u.val, hU u.property⟩ x) = (χ u : ℂ) * a.val x :=
      a.property ((Subgroup.subgroupOfEquivOfLe hU).symm u) x
    have hb : b.val (σ ⟨v.val, hU v.property⟩ y) = (χ v : ℂ) * b.val y :=
      b.property ((Subgroup.subgroupOfEquivOfLe hU).symm v) y
    rw [ha, hb, hc]
  refine ⟨⟨ℓ, hm⟩, Prod.ext ?_ ?_⟩
  · apply Subtype.ext
    ext x
    change ℓ (j x) = a.val x
    simpa using he x 0
  · apply Subtype.ext
    ext y
    change ℓ (ρ ε (j y)) = b.val y
    simpa using he 0 y

/-- A two-summand restriction gives two independent functionals on one piece. -/
def equiv (hε : ε * ε = 1) (hj : Tempered.ConjugatePieces H ε ρ σ j) :
    functionals U χ ρ ≃ₗ[ℂ] componentSpace hU χ σ × componentSpace hU χ σ :=
  LinearEquiv.ofBijective (pair hU hχ j)
    ⟨pair_injective hU hχ hj, pair_surjective hU hχ hj hε⟩

include hχ hj in
theorem finrank (hε : ε * ε = 1) [Module.Finite ℂ (componentSpace hU χ σ)] :
    Module.finrank ℂ (functionals U χ ρ) = 2 * Module.finrank ℂ (componentSpace hU χ σ) := by
  rw [(equiv hU hχ hε hj).finrank_eq, Module.finrank_prod, two_mul]

include hχ hj in
theorem generic_iff (hε : ε * ε = 1) :
    Nontrivial (functionals U χ ρ) ↔ Nontrivial (componentSpace hU χ σ) := by
  rw [(equiv hU hχ hε hj).toEquiv.nontrivial_congr]
  constructor
  · intro h
    by_contra! hn
    exact not_nontrivial _ h
  · intro h
    infer_instance

/-- Restriction to the first summand identifies each sign space with
the whole space of functionals on that summand. -/
def signEquiv (hε : ε * ε = 1) (hj : Tempered.ConjugatePieces H ε ρ σ j)
    (s : ℂ) (hs : s * s = 1) :
    Module.End.eigenspace (Outer.pullback hχ ρ) s ≃ₗ[ℂ] componentSpace hU χ σ := by
  let D := Module.End.eigenspace (Outer.pullback hχ ρ) s
  let p := pair hU hχ j
  have flip (ℓ : D) : (p ℓ.val).2 = s • (p ℓ.val).1 := by
    have he := Module.End.mem_eigenspace_iff.mp ℓ.property
    have h := pair_pullback hU hχ j hε ℓ.val
    rw [he, map_smul] at h
    exact congrArg Prod.fst h.symm
  refine LinearEquiv.ofBijective ((restrict hU χ j).comp D.subtype) ⟨?_, ?_⟩
  · intro ℓ m he
    change (p ℓ.val).1 = (p m.val).1 at he
    apply Subtype.ext
    apply pair_injective hU hχ hj
    exact Prod.ext he ((flip ℓ).trans ((congrArg (s • ·) he).trans (flip m).symm))
  · intro a
    obtain ⟨ℓ, he⟩ := pair_surjective hU hχ hj hε (a, s • a)
    have hd : ℓ ∈ D := by
      apply Module.End.mem_eigenspace_iff.mpr
      apply pair_injective hU hχ hj
      rw [pair_pullback hU hχ j hε, map_smul, he]
      refine Prod.ext rfl ?_
      change a = s • s • a
      rw [smul_smul, hs, one_smul]
    exact ⟨⟨ℓ, hd⟩, congrArg Prod.fst he⟩

end Component

end Langlands.Endoscopy.GenericIntertwining
