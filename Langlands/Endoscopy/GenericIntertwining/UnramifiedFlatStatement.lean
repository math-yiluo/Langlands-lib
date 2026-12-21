import Langlands.Endoscopy.GenericIntertwining.SameLeviContinuation
import Langlands.Endoscopy.GenericIntertwining.UnramifiedTwist

/-! # The compact picture for unramified twists

If `K` is an open subgroup with `G = Q.P K` and the valuation vector `H` is trivial on
the Levi components of the elements of `Q.P ∩ K`, then every section of the induced
representation of an unramified twist `π_{s₀}` lies in a family of sections of the
`I_Q(π_s)` whose restriction to `K` does not depend on `s`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u v w

/-- Let `Q` be a parabolic decomposition with Levi factor `M`, `K` an open subgroup with
`G = Q.P K`, and `H : M →* Multiplicative (ι → ℤ)` trivial on the Levi components of
the elements of `Q.P ∩ K`. Then for every representation `π` of `M` and every `q`, the
family of twists `π_s = π ⊗ q^{-⟨s, H(·)⟩}` has flat extensions for `K`
(`LeviParabolic.HasFlatExtensions`). -/
def UnramifiedFlatStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {ι : Type w} [Fintype ι]
    {M : Subgroup G} (Q : LeviParabolic M) (K : Subgroup G) (π : Representation ℂ M V)
    (H : M →* Multiplicative (ι → ℤ)) (q : ℝ),
    IsOpen (K : Set G) →
    (∀ g : G, ∃ p ∈ Q.P, ∃ k ∈ K, g = p * k) →
    (∀ p : Q.P, (p : G) ∈ K → H (Q.toParabolic.split.projection p) = 1) →
    Q.HasFlatExtensions K (unramifiedTwist π H q)

end Langlands.Endoscopy.GenericIntertwining
