import Langlands.Endoscopy.GenericIntertwining.SameLeviGallery
import Langlands.Endoscopy.GenericIntertwining.SameLeviContinuation

/-! # Multiplicativity of the value of a normalized meromorphic same-Levi family

If, as identities of meromorphic families, the unnormalized family `J_s` satisfies
the Plancherel comparison on `S`, is multiplicative where the chamber distance is
additive and is the identity on the diagonal, and the normalizing scalars `r_s` are
nonzero and multiplicative where the distance is additive, then the value at any
point `s₀` of the normalized family `r_s⁻¹ J_s` is multiplicative on `S` and the
identity on the diagonal (Arthur, Proposition 2.3.1, (2.3.9), at a point where the
normalized family is holomorphic).
-/

noncomputable section

open Topology

namespace Langlands.Endoscopy.GenericIntertwining

universe u v w

/-- Let `S` be a finite set of parabolic decompositions with Levi factor `M` and `d` a
chamber distance on `S`, `K` a subgroup with `G = Q.P K` for every `Q` in `S`, and
`π_s` representations of `M` on `V`, indexed by a complex normed space `Λ`, such that
for `Q` in `S` every section of `I_Q(π_s)` lies in a family of sections flat for `K`
(`LeviParabolic.HasFlatExtensions`). Let `J_s` be same-Levi families
for `π_s` and `r_s` scalars, `r s Q Q' = r_{Q'|Q}(s)`. Suppose that on a dense open
set of parameters `J_s` is multiplicative on the triples of `S` where `d` is additive
and is the identity on the diagonal of `S`, and `r_s` is nonzero on `S × S` and
multiplicative on the same triples; and that `J_s` satisfies the Plancherel
comparison on `S` (`SameLeviFamily.PlancherelOn`). If `R` is the value at `s₀` of
the normalized family `r_s⁻¹ J_s` (`SameLeviFamily.IsNormalizedValue`), then `R` is
multiplicative on `S` and `R_{Q|Q}` is the identity for `Q` in `S`. -/
def NormalizedValueGalleryStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {Λ : Type w} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]
    {M : Subgroup G} (K : Subgroup G) (S : Set (LeviParabolic M))
    (d : LeviParabolic M → LeviParabolic M → ℕ) (π : Λ → Representation ℂ M V)
    (J : ∀ s, SameLeviFamily M (π s)) (r : Λ → LeviParabolic M → LeviParabolic M → ℂ)
    (s₀ : Λ) (R : SameLeviFamily M (π s₀)),
    S.Finite → ChamberDistance S d →
    (∀ Q ∈ S, ∀ g : G, ∃ p ∈ Q.P, ∃ k ∈ K, g = p * k) →
    (∀ Q ∈ S, Q.HasFlatExtensions K π) →
    (∃ O : Set Λ, IsOpen O ∧ Dense O ∧ ∀ s ∈ O,
      (J s).AdditiveOn S d ∧ ScalarAdditiveOn S d (r s) ∧
      (∀ Q ∈ S, ∀ Q' ∈ S, r s Q Q' ≠ 0) ∧
      ∀ Q ∈ S, ∀ f : Q.toParabolic.sections (π s), J s Q Q f = f) →
    SameLeviFamily.PlancherelOn S π J r →
    SameLeviFamily.IsNormalizedValue K S π J r s₀ R →
    R.MultiplicativeOn S ∧ ∀ Q ∈ S, ∀ f : Q.toParabolic.sections (π s₀), R Q Q f = f

end Langlands.Endoscopy.GenericIntertwining
