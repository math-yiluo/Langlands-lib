import Langlands.Endoscopy.GenericIntertwining.ComponentWeyl

/-! # Recovering the two inducing functionals from a single Levi projection -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.Component.Reflection

open Whittaker

universe g v w

variable {G : Type g} [Group G] {H U : Subgroup G} {χ : U →* ℂˣ} {ε : G}
    {V : Type v} [AddCommGroup V] [Module ℂ V] {W : Type w} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ H W}
    {j : σ.IntertwiningMap (ρ.comp H.subtype)} (r : Reflection H ε)
    (hj : Tempered.ConjugatePieces H ε ρ σ j)

/-- Coordinates in the direct sum given by `j` and `ρ ε ∘ j`. -/
def first (hj : Tempered.ConjugatePieces H ε ρ σ j) : V →ₗ[ℂ] W :=
  (LinearMap.fst ℂ W W).comp (LinearEquiv.ofBijective
    (j.toLinearMap.coprod (ρ ε ∘ₗ j.toLinearMap)) hj).symm.toLinearMap

theorem first_apply (x y : W) : first hj (j x + ρ ε (j y)) = x := by
  let e := LinearEquiv.ofBijective (j.toLinearMap.coprod (ρ ε ∘ₗ j.toLinearMap)) hj
  exact congrArg Prod.fst (e.symm_apply_apply (x,y))

include r in
theorem first_translate (x y : W) : first hj (ρ ε (j x + ρ ε (j y))) = y := by
  rw [map_add, ← Module.End.mul_apply, ← map_mul, r.sq, map_one, Module.End.one_apply,
    add_comm, first_apply]

/-- The projection onto the first summand intertwines the subgroup action. -/
def projection (r : Reflection H ε) (hj : Tempered.ConjugatePieces H ε ρ σ j) :
    Representation.IntertwiningMap (ρ.comp H.subtype) σ where
  toLinearMap := first hj
  isIntertwining' h := by
    apply LinearMap.ext
    intro v
    obtain ⟨⟨x,y⟩,rfl⟩ := hj.2 v
    let k : H := ⟨ε * h.val * ε, r.right_coset (ε * h.val)
      (fun hh => r.outside ((H.mul_mem_cancel_right h.property).mp hh))⟩
    have hc : ρ h.val (ρ ε (j y)) = ρ ε (j (σ k y)) := by
      rw [j.isIntertwining]
      change ρ h.val (ρ ε (j y)) = ρ ε (ρ (ε * h.val * ε) (j y))
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
        ← mul_assoc, ← mul_assoc, r.sq, one_mul]
    change first hj (ρ h.val (j x + ρ ε (j y))) = σ h (first hj (j x + ρ ε (j y)))
    have hh : ρ h.val (j x) = j (σ h x) := (j.isIntertwining _ _ h x).symm
    rw [map_add, hc, hh, first_apply, first_apply]

include r in
/-- Write any functional as two pullbacks from one constituent. -/
theorem expand (ℓ : Module.Dual ℂ V) :
    ℓ = (ℓ.comp j.toLinearMap).comp (first hj) +
      ((ℓ.comp (ρ ε ∘ₗ j.toLinearMap)).comp (first hj)).comp (ρ ε) := by
  apply LinearMap.ext
  intro v
  obtain ⟨⟨x,y⟩,rfl⟩ := hj.2 v
  change ℓ (j x + ρ ε (j y)) = ℓ (j (first hj (j x + ρ ε (j y)))) +
    ℓ (ρ ε (j (first hj (ρ ε (j x + ρ ε (j y))))))
  rw [first_apply, r.first_translate, map_add]

/-- Both terms have the required equivariance on the subgroup. -/
theorem expand_whittaker (hU : U ≤ H) (hc : Outer.Preserves ε U χ) (ℓ : functionals U χ ρ) :
    ℓ.val = (pair hU hc j ℓ).1.val.comp (r.projection hj).toLinearMap +
      ((pair hU hc j ℓ).2.val.comp (r.projection hj).toLinearMap).comp (ρ ε) :=
  r.expand hj ℓ.val

/-- Constancy of the first projection only needs fixed summand maps. -/
theorem first_eq {ρ' : Representation ℂ G V} {σ' : Representation ℂ H W}
    {j' : σ'.IntertwiningMap (ρ'.comp H.subtype)} (hj' : Tempered.ConjugatePieces H ε ρ' σ' j')
    (he : ρ ε = ρ' ε) (hi : j.toLinearMap = j'.toLinearMap) : first hj = first hj' := by
  apply LinearMap.ext
  intro v
  obtain ⟨⟨x,y⟩,rfl⟩ := hj.2 v
  change first hj (j x + ρ ε (j y)) = first hj' (j.toLinearMap x + ρ ε (j.toLinearMap y))
  rw [first_apply, he, hi]
  exact (first_apply hj' x y).symm

variable [TopologicalSpace G] {D : Parabolic G} (hN : D.N ≤ H) (he : ε ∈ D.M)
    {π : Representation ℂ D.M V} {τ : Representation ℂ (H.subgroupOf D.M) W}
    {i : τ.IntertwiningMap (π.comp (H.subgroupOf D.M).subtype)}

/-- Projection with the Levi intersection viewed inside `H`, as required by `project`. -/
def leviProjection (r : Reflection H ε) (hN : D.N ≤ H) (he : ε ∈ D.M)
    (hi : Tempered.ConjugatePieces (H.subgroupOf D.M) ⟨ε,he⟩ π τ i) :
    (leviPart hN π).IntertwiningMap (τ.comp (leviSwap hN).toMonoidHom) where
  toLinearMap := first hi
  isIntertwining' m := ((r.inside he).projection hi).isIntertwining' (leviSwap hN m)

end Langlands.Endoscopy.GenericIntertwining.Component.Reflection
