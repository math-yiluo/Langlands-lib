import Langlands.Representation.Jacquet.RestrictedCoinvariantDetection
import Langlands.Representation.Twist.Definitions

/-! # Coinvariant maps from intertwiners on a subgroup image -/

noncomputable section

namespace Langlands.Jacquet

universe uR uS uG uV uW

variable {R : Type uR} [Field R] {S : Type uS} [Group S] {G : Type uG} [Group G]
  {V : Type uV} [AddCommGroup V] [Module R V] {W : Type uW} [AddCommGroup W] [Module R W]
  (q : S →* G) (ρ : Representation R S V) (σ : Representation R G W)
  (f : ρ.IntertwiningMap (σ.comp q))
  (U L : Subgroup S) (U' L' : Subgroup G)
  (hU : U ≤ U'.comap q) (hL : L ≤ L'.comap q)
  (hUL : L ≤ Subgroup.normalizer U) (hU'L' : L' ≤ Subgroup.normalizer U')

/-- The restriction of a group homomorphism between specified subgroups. -/
def coinvariantSubgroupMap : L →* L' where
  toFun l := ⟨q l.val, hL l.property⟩
  map_one' := Subtype.ext q.map_one
  map_mul' a b := Subtype.ext (q.map_mul a.val b.val)

/-- An intertwiner into a restricted representation descends through the two radical
quotients if the radical on the source maps into the radical on the target. -/
def coinvariantMapThroughSubgroup :
    (action ρ U L hUL).IntertwiningMap
      ((action σ U' L' hU'L').comp (coinvariantSubgroupMap q L L' hL)) := by
  let F := (mk σ U').comp f.toLinearMap
  have hF (u : U) : F ∘ₗ ρ u.val = F := by
    apply LinearMap.ext
    intro x
    change mk σ U' (f (ρ u.val x)) = mk σ U' (f x)
    rw [f.isIntertwining]
    exact mk_apply_subgroup σ U' ⟨q u.val, hU u.property⟩ (f x)
  refine ⟨lift ρ U F hF, fun l => ?_⟩
  apply Representation.Coinvariants.hom_ext
  apply LinearMap.ext
  intro x
  change mk σ U' (f (ρ l.val x)) = mk σ U' (σ (q l.val) (f x))
  exact congrArg (mk σ U') (f.isIntertwining ρ (σ.comp q) l.val x)

@[simp]
theorem coinvariantMapThroughSubgroup_mk (v : V) :
    coinvariantMapThroughSubgroup q ρ σ f U L U' L' hU hL hUL hU'L' (mk ρ U v) = mk σ U' (f v) := rfl

/-- If the target is irreducible and its coinvariants are nonzero, a nonzero
intertwiner gives a nonzero coinvariant map whenever the normalizing subgroup
meets every coset of the image of the group of the intertwiner. -/
theorem exists_coinvariantMapThroughSubgroup_ne_zero
    (hσ : σ.IsIrreducible) (hW : Nontrivial (Coinvariants σ U'))
    (hPN : ∀ g : G, ∃ l : L', ∃ x : S, (l : G) * q x = g)
    (hf : ∃ x, f x ≠ 0) :
    ∃ v, coinvariantMapThroughSubgroup q ρ σ f U L U' L' hU hL hUL hU'L' v ≠ 0 := by
  let S₀ : Subrepresentation (σ.comp q.range.subtype) :=
    { toSubmodule := LinearMap.range f.toLinearMap
      apply_mem_toSubmodule := by
        intro g x hx
        obtain ⟨v, rfl⟩ := hx
        obtain ⟨y, hy⟩ := g.property
        refine ⟨ρ y v, ?_⟩
        exact (f.isIntertwining ρ (σ.comp q) y v).trans
          (congrArg (fun z : G => σ z (f v)) hy) }
  have hS : S₀ ≠ ⊥ := by
    obtain ⟨x, hx⟩ := hf
    intro he
    apply hx
    have hm : f x ∈ S₀ := ⟨x, rfl⟩
    rwa [he] at hm
  have hPN' (g : G) : ∃ l : L', ∃ x : q.range, (l : G) * x.val = g := by
    obtain ⟨l, x, hx⟩ := hPN g
    exact ⟨l, ⟨q x, ⟨x, rfl⟩⟩, hx⟩
  obtain ⟨w, hw, hn⟩ := exists_mem_subrepresentation_mk_ne_zero σ hσ hU'L' hPN' hW S₀ hS
  obtain ⟨v, rfl⟩ := hw
  exact ⟨mk ρ U v, hn⟩

end Langlands.Jacquet
