import Langlands.Stabilization.Local.Weighted.Expansions.Untwisting
import Mathlib.Algebra.Ring.Aut

/-! # Central descent of the representative of the twisting chart -/

noncomputable section
open Topology

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u

/-- Realize the chosen central subgroup over a splitting field as units of
a finite-dimensional algebra with semilinear action. For an induced torus
this algebra is a product of copies of the splitting field. -/
structure CentralUnits {k L : Type u} [Field k] [Field L] [Algebra k L]
    (Γ : Subgroup (L ≃ₐ[k] L)) (A B : Type u) [CommRing A] [Algebra L A]
    [Group B] [MulDistribMulAction Γ B] where
  action : Γ →* RingAut A
  semilinear : ∀ (σ : Γ) (a : L) (v : A), action σ (a • v) = σ.val a • action σ v
  z : Aˣ →* B
  injective : Function.Injective z
  central : ∀ a, z a ∈ Subgroup.center B
  equivariant : ∀ (σ : Γ) a, z (Units.map (action σ).toMonoidHom a) = σ • z a

/-- In the initial extension of III.2.3, descend a lift implementing the
twist whose Galois differences are central units. -/
def TwistDescentStatement : Prop :=
  ∀ {k L : Type u} [Field k] [Infinite k] [Field L] [Algebra k L]
    {Γ : Subgroup (L ≃ₐ[k] L)} [Finite Γ]
    {A B : Type u} [CommRing A] [Algebra L A] [FiniteDimensional L A]
    [Group B] [MulDistribMulAction Γ B] (C : CentralUnits Γ A B)
    {G H T : Type u} [Group G] [Group H] [CommGroup T]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace T]
    (θ : G ≃* G) (i : G →* H) (q : H →* T) (e : H →* B) (b : B),
    IsClosedEmbedding i → Continuous q → q.ker = i.range →
    Function.Injective e → (∀ h, h ∈ e.range ↔ ∀ σ : Γ, σ • h = h) →
    (∀ g, b * e (i g) = e (i (θ g)) * b) →
    (∀ σ : Γ, b⁻¹ * (σ • b) ∈ C.z.range) →
    ∃ E : TwistExtension θ H T, E.i = i ∧ E.q = q ∧
      (∃ a, e E.t = b * C.z a) ∧
      ∀ t : H, (∃ a, e t = b * C.z a) →
        ∃ w : H, w ∈ Subgroup.center H ∧ t = E.t * w

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.TwistDescentStatement
