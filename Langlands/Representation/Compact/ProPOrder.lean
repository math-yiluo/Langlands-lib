import Langlands.Representation.Compact.NormalizedAverage
import Langlands.Cohomology.DivisibleSystem.ProPInvariants

/-! # Invertible pro-order and averaging on pro-p subgroups -/

namespace Langlands.Compact

universe u v w
variable {k : Type u} [Field k] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {p : ℕ}

/-- Each finite quotient order divides a power of a unit. -/
theorem InvertibleProOrder.of_isPGroup_quotients [CompactSpace G]
    (hG : ∀ N : OpenNormalSubgroup G, IsPGroup p (G ⧸ N.toSubgroup))
    (hp : IsUnit (p : k)) : InvertibleProOrder k G := by
  apply InvertibleProOrder.iff_openNormal.mpr
  intro N
  let := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  obtain ⟨n, hn⟩ := (hG N).exists_card_dvd_pow
  exact InvertibleProOrder.isUnit_of_dvd hn (by rw [Nat.cast_pow]; exact hp.pow n)

theorem InvertibleProOrder.of_isProPSubgroup {H : Subgroup G}
    (h : Cohomology.IsProPSubgroup p H) (hp : IsUnit (p : k)) : InvertibleProOrder k H := by
  let := h.compactSpace
  exact InvertibleProOrder.of_isPGroup_quotients h.isPGroup hp

variable {V : Type w} [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) (hρ : IsSmooth ρ) {H : Subgroup G}
  (h : Cohomology.IsProPSubgroup p H) (hp : IsUnit (p : k))

/-- The normalized projector for a pro-`p` subgroup when `p` is a unit. -/
noncomputable def proPAverage : V →ₗ[k] V :=
  normalizedAverage ρ hρ H (isCompact_iff_compactSpace.mpr h.compactSpace)
    (InvertibleProOrder.of_isProPSubgroup h hp)

theorem proPAverage_isProj : LinearMap.IsProj (fixedVectors ρ H) (proPAverage ρ hρ h hp) :=
  normalizedAverage_isProj _ _ _ _ _

theorem proPAverage_apply {g : G} (hg : g ∈ H) (x : V) :
    proPAverage ρ hρ h hp (ρ g x) = proPAverage ρ hρ h hp x :=
  normalizedAverage_apply _ _ _ _ _ hg x

end Langlands.Compact
