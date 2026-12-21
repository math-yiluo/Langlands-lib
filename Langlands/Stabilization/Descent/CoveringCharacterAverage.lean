import Mathlib.RepresentationTheory.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Module

/-! # Character averaging over compact choices in MW VII.4.6 -/

namespace Langlands.Stabilization.Descent

open scoped Classical

universe u v w z

/-- The projection (3) of MW VII.4.6 and its use in subtracting the proper
endoscopic terms. The adelic group factors as `R V H K`, with `H` the group at
the places of `S` outside `V`. Inversion identifies the right cosets `N \ H`
with `H ⧸ N`. The maps `T` transform under `V` and change with the compacts
by the indicated characters. The linear forms `L` are independent of these
choices. -/
def CoveringCharacterAverageStatement : Prop :=
  ∀ {G : Type u} [Group G] (R V H K : Subgroup G)
    (_fac : ∀ g : G, ∃ (a : R) (v : V) (h : H) (k : K),
      g = a.val * v.val * h.val * k.val)
    (N : Subgroup H) [Fintype (H ⧸ N)] (r : H ⧸ N → H)
    (_hr : ∀ x, (↑((r x)⁻¹) : H ⧸ N) = x)
    {D : Type v} [Fintype D] (ω : D → G →* ℂˣ)
    (_hR : ∀ d, R ≤ (ω d).ker) (_hK : ∀ d, K ≤ (ω d).ker)
    (_hN : ∀ d, N ≤ ((ω d).comp H.subtype).ker)
    {E : Type w} [AddCommGroup E] [Module ℂ E] (π : Representation ℂ V E)
    (f : E) (_hf : ∀ v : V, π v f = f)
    {A : D → Type z} [∀ d, AddCommGroup (A d)] [∀ d, Module ℂ (A d)]
    (T : ∀ d, H → E →ₗ[ℂ] A d)
    (_hV : ∀ d (v : V) h t, T d h (π v t) = (ω d v.val : ℂ) • T d h t)
    (_hH : ∀ d (h : H) t, T d h t = (ω d h.val : ℂ)⁻¹ • T d 1 t)
    (L : ∀ d, A d →ₗ[ℂ] ℂ),
    let m := (Fintype.card (H ⧸ N) : ℂ)
    (∀ d, m⁻¹ * ∑ x, L d (T d (r x) f) =
      if ω d = 1 then L d (T d 1 f) else 0) ∧
    ∀ (i : D → ℂ) (B : H → ℂ) (b : ℂ),
      (∀ h, B h - ∑ d, i d * L d (T d h f) = b) →
      m⁻¹ * (∑ x, B (r x)) -
        (∑ d ∈ Finset.univ.filter (fun d => ω d = 1), i d * L d (T d 1 f)) = b

end Langlands.Stabilization.Descent
