import Langlands.Representation.Archimedean.StandardModule
import Langlands.Representation.RealReductive.InductionRepresentation
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.ParabolicLanglands

/-!
# Central characters of normalized induction

A central element has a component in the centre of the zero Levi and a
component in the central split subgroup. The two components act through
the inducing central character and the exponential parameter.
-/

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- In inner type, an element `z` of `Z(G)` has a unique factorization `m exp H`
with `m ∈ Z(M)` and `H ∈ 𝔞_G`. The displayed character acts on normalized
induction and on each of its Hilbert subquotients. -/
def BasicCentralCharacterStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsInnerType →
  ∀ P : ParabolicPair R,
    let IsFactorization := fun (z : Subgroup.center G)
        (p : Subgroup.center P.zeroLeviSubgroup × P.splitPart) =>
      (⟨p.2.val, P.splitPart_le p.2.property⟩ : R.lieAlgebra) ∈ R.lieSplitComponent ∧
      (z : G) = (p.1.val : G) * (P.splitPartExp p.2 : G)
    Subgroup.center G ≤ P.leviSubgroup ∧
    (∀ z : Subgroup.center G, ∃! p, IsFactorization z p) ∧
    ∀ (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
      (ωδ : Subgroup.center P.zeroLeviSubgroup →* ℂˣ),
    (∀ (m : Subgroup.center P.zeroLeviSubgroup) (x : δ.Space),
      δ.action m.val x = (ωδ m : ℂ) • x) →
    let V := P.normalizedInductionSpace δ ν
    let π := P.normalizedInductionRep δ ν
    ∃ ω : Subgroup.center G →* ℂˣ,
      (∀ z p, IsFactorization z p → (ω z : ℂ) = (ωδ p.1 : ℂ) * Complex.exp (ν p.2)) ∧
      HasCentralCharacter R (linearRepresentation π) ω ∧
      ∀ (Q : HilbertRepresentation.{v, max v w} G) (U : Submodule ℂ V)
        (hU : ∀ (g : G) (x : U), π g x.val ∈ U) (q : U →L[ℂ] Q.Space),
        IsClosed (U : Set V) → Function.Surjective q →
        (∀ (g : G) (x : U), q ⟨π g x.val, hU g x⟩ = Q.action g (q x)) →
        HasCentralCharacter R (linearRepresentation Q.action) ω

end Langlands.RealReductive
