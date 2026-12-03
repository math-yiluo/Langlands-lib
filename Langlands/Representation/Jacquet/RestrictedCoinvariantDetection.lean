import Langlands.Representation.Jacquet.Coinvariants
import Mathlib.RepresentationTheory.Irreducible

/-! # Detecting radical coinvariants after restricting to a subgroup -/

namespace Langlands.Jacquet

universe uR uG uV

variable {k : Type uR} [Field k] {G : Type uG} [Group G]
  {V : Type uV} [AddCommGroup V] [Module k V]

/-- The largest invariant subspace of `ρ` contained in the radical coinvariant kernel. -/
def coinvariantKernelCore (ρ : Representation k G V) (U : Subgroup G) : Subrepresentation ρ where
  toSubmodule := ⨅ g : G, (relations ρ U).comap (ρ g)
  apply_mem_toSubmodule := by
    intro g v hv
    rw [Submodule.mem_iInf] at hv ⊢
    intro b
    change ρ b (ρ g v) ∈ relations ρ U
    rw [← Module.End.mul_apply, ← map_mul]
    exact hv (b * g)

/-- In an irreducible representation, a nonzero invariant subspace for `N` has
nonzero image in the `U`-coinvariants, provided the latter are nonzero and
the normalizing subgroup `P` meets every right coset of `N`. -/
theorem exists_mem_subrepresentation_mk_ne_zero
    (ρ : Representation k G V) (hρ : ρ.IsIrreducible)
    {N P U : Subgroup G} (hPU : P ≤ Subgroup.normalizer U)
    (hPN : ∀ g : G, ∃ p : P, ∃ n : N, (p : G) * n = g)
    (hU : Nontrivial (Coinvariants ρ U))
    (S : Subrepresentation (ρ.comp N.subtype)) (hS : S ≠ ⊥) :
    ∃ v ∈ S, mk ρ U v ≠ 0 := by
  by_contra h
  push Not at h
  let T := coinvariantKernelCore ρ U
  have hST : S.toSubmodule ≤ T.toSubmodule := by
    intro v hv
    change v ∈ ⨅ g : G, (relations ρ U).comap (ρ g)
    rw [Submodule.mem_iInf]
    intro g
    obtain ⟨p, n, rfl⟩ := hPN g
    change ρ ((p : G) * n) v ∈ relations ρ U
    rw [map_mul, Module.End.mul_apply]
    apply relations_stable ρ U P hPU p
    exact (mk_eq_zero ρ U _).mp (h _ (S.apply_mem_toSubmodule n hv))
  have hT : T = ⊤ := by
    rcases hρ.eq_bot_or_eq_top T with hbot | htop
    · apply (hS (le_antisymm ?_ bot_le)).elim
      rw [hbot] at hST
      exact hST
    · exact htop
  have hzero (v : V) : mk ρ U v = 0 := by
    apply (mk_eq_zero ρ U v).mpr
    have hv : v ∈ T := by rw [hT]; trivial
    have hv' : v ∈ ⨅ g : G, (relations ρ U).comap (ρ g) := hv
    have h1 := ((Submodule.mem_iInf _).mp hv') (1 : G)
    change ρ 1 v ∈ relations ρ U at h1
    simpa only [map_one, Module.End.one_apply] using h1
  obtain ⟨x, y, hxy⟩ := hU
  obtain ⟨v, rfl⟩ := mk_surjective ρ U x
  obtain ⟨w, rfl⟩ := mk_surjective ρ U y
  exact hxy ((hzero v).trans (hzero w).symm)

end Langlands.Jacquet
