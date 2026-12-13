import Langlands.Representation.RealReductive.AlgebraicSubquotientTheoremStatement
import Langlands.Representation.RealReductive.SubquotientGlobalizationProof
import Langlands.Representation.RealReductive.InductionFrobenius
import Langlands.Representation.RealReductive.LanglandsClassification.NormalizedInductionCompactUnitary

/-! # Hilbert globalizations of irreducible `(𝔤_ℂ, K)`-modules -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w₀

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- In inner type, if every irreducible `(𝔤_ℂ, K)`-module is a subquotient of a minimal principal
series (`AlgebraicSubquotientTheoremStatement`), then every irreducible `(𝔤_ℂ, K)`-module is
isomorphic to the Harish-Chandra module of an admissible Hilbert representation on which `K` acts
unitarily. -/
theorem exists_hilbertGlobalization_of_algebraicSubquotient
    (hsub : AlgebraicSubquotientTheoremStatement.{u, v, w, w₀})
    (R : RealReductiveGroup 𝔸 G) (hR : R.IsInnerType) (P : ParabolicPair R) (hP : P.IsMinimal)
    (X : GKModule.{u, v, w} R) (hX : X.IsIrreducible) :
    ∃ (π : HilbertRepresentation.{v, max v w₀} G)
      (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet))
      (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet))
      (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ),
      Langlands.Archimedean.IsAdmissible π.action R.maximalCompact ∧
      (∀ (k : R.maximalCompact) (x y : π.Space),
        ⟪π.action (k : G) x, π.action (k : G) y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
      X.IsEquivalent (GKModule.ofRepresentation π.toFrechet ρ dπ h) := by
  obtain ⟨d, Y, W, i, q, hi, hinj, hq, hsurj⟩ := hsub 𝔸 G R hR P hP X hX
  let πps := P.normalizedInduction d.inducing d.exponent
  have hadm : Langlands.Archimedean.IsAdmissible πps.action R.maximalCompact :=
    P.isAdmissible_normalizedInduction_of_isIrreducible d.inducing d.exponent d.unitary
      d.irreducible
  have hunit : ∀ (k : R.maximalCompact) (x y : πps.Space),
      ⟪πps.action (k : G) x, πps.action (k : G) y⟫_ℂ = ⟪x, y⟫_ℂ :=
    normalizedInductionCompactUnitary (R := R) P d.inducing d.exponent
  exact subquotientGlobalization 𝔸 G R hR πps hadm hunit Y.compactAction Y.lieAction
    Y.isHarishChandraModule W X i q hi hinj hq hsurj

end Langlands.RealReductive
