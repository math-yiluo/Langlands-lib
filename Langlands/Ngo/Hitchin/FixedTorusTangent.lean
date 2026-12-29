import Langlands.Ngo.Hitchin.FixedTorusCoinvariants

/-! # Finiteness and the tangent space criterion for a fixed torus -/

noncomputable section
set_option autoImplicit false
universe u v w d
open CategoryTheory AlgebraicGeometry Representation
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

/-- Finiteness follows from the integral coinvariant condition. Formal
unramifiedness tests fixed cocharacter vectors over the ground field. -/
def FixedTorusTangentStatement : Prop :=
  ∀ (k : Type u) [Field k] {I : Type v} [Fintype I] {N : Type w} [AddCommGroup N]
    (b : Module.Basis I ℤ N) {G : Type d} [Group G] [Fintype G] (ρ : Representation ℤ G N),
    let T := fixedTorus k b ρ
    (Finite ρ.Coinvariants → IsFinite T.X.hom) ∧
    (FormallyUnramified T.X.hom ↔
      ∀ x : I → k, (∀ g j, ∑ i, b.repr (ρ g (b i)) j • x i = x j) → x = 0)

end Langlands.Ngo.Hitchin
