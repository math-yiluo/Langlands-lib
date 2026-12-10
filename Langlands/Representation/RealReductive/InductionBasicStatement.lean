import Langlands.Representation.RealReductive.GlobalCharacterStatement
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.LeviGroup
import Langlands.Representation.RealReductive.ParabolicSubgroups

/-! # Unitarity, induction in stages, and admissibility -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean
open scoped Pointwise

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Induction through a parabolic of the zero Levi is isometric induction
from the refining parabolic, with the exponent given by its two
restrictions. The isometry intertwines the `G`-actions and evaluates the
inner section at the identity of the zero Levi in the function model.
See Knapp 1986, §VII.2, (7.5), printed p. 171. -/
def HasParabolicInductionInStages (P : ParabolicPair R) (Q : ParabolicPair P.zeroLevi) : Prop :=
  ∃ (P' : ParabolicPair R) (eA : (Q.splitPart × P.splitPart) ≃ₗ[ℝ] P'.splitPart)
    (eM : Q.zeroLeviSubgroup ≃* P'.zeroLeviSubgroup),
    (∀ X Y, (eA (X, Y) : 𝔸) = (X : 𝔸) + (Y : 𝔸)) ∧
      (∀ m : Q.zeroLeviSubgroup, (eM m : G) = (m.val : G)) ∧
      (P'.splitSubgroup : Set G) =
        (Q.splitSubgroup.map P.zeroLeviSubgroup.subtype : Set G) * (P.splitSubgroup : Set G) ∧
      (P'.nilradicalSubgroup : Set G) =
        (Q.nilradicalSubgroup.map P.zeroLeviSubgroup.subtype : Set G) *
          (P.nilradicalSubgroup : Set G) ∧
      (∀ X : Q.splitPart, P'.rho (eA (X, 0)) = Q.rho X) ∧
      (∀ Y : P.splitPart, P'.rho (eA (0, Y)) = P.rho Y) ∧
      ∀ (σ : HilbertRepresentation.{v, w} Q.zeroLeviSubgroup)
        (νQ : Q.ComplexDual) (νP : P.ComplexDual), σ.IsUnitary →
        ∃ (σ' : HilbertRepresentation.{v, w} P'.zeroLeviSubgroup)
          (ν' : P'.ComplexDual) (U : σ.Space ≃ₗᵢ[ℂ] σ'.Space),
          (∀ m x, U (σ.action m x) = σ'.action (eM m) (U x)) ∧
            (∀ X Y, ν' (eA (X, Y)) = νQ X + νP Y) ∧
            let intermediate := Q.normalizedInduction σ νQ
            let iterated := P.normalizedInduction intermediate νP
            let direct := P'.normalizedInduction σ' ν'
            ∃ e : iterated.Space ≃ₗᵢ[ℂ] direct.Space,
              (∀ g x, e (iterated.action g x) = direct.action g (e x)) ∧
                ∀ f : P'.normalizedInductionSmooth σ' ν',
                  ∃ F : P.normalizedInductionSmooth intermediate νP,
                    e (P.normalizedInductionEmbed intermediate νP F) =
                      P'.normalizedInductionEmbed σ' ν' f ∧
                    ∀ g : G, ∃ Fg : Q.normalizedInductionSmooth σ νQ,
                      F.val g = Q.normalizedInductionEmbed σ νQ Fg ∧
                        ∀ m : P.zeroLeviSubgroup, U (Fg.val m) = f.val (g * (m : G))

/-- For a linear real reductive group of inner type, normalized induction
is unitary for imaginary exponent and unitary inducing data. Induction in
stages is isometric. For irreducible unitary inducing data, one bound
`C dim τ` for the `K`-type multiplicities works at every complex exponent,
and each induced representation is admissible. See Knapp 1986, §VII.2,
printed pp. 169–171, and Proposition 8.4, printed p. 207. -/
def InductionBasicStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R),
    R.IsInnerType →
    (∀ (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual),
        σ.IsUnitary → (∀ H : P.splitPart, (ν H).re = 0) →
        (P.normalizedInduction σ ν).IsUnitary) ∧
      (∀ Q : ParabolicPair P.zeroLevi, HasParabolicInductionInStages.{u, v, w} P Q) ∧
      (∀ σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup, σ.IsUnitary → σ.IsIrreducible →
        ∃ C : ℝ, ∀ ν : P.ComplexDual,
          let induced := P.normalizedInduction σ ν
          Langlands.Archimedean.IsAdmissible induced.action R.maximalCompact ∧
            HasKTypeMultiplicityBound R induced C)

end Langlands.RealReductive
