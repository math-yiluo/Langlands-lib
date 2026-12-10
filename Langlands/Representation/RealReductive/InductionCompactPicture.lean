import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.InductionStatementProof

/-! # The compact picture of the normalized induced representation

For a linear real reductive group `R : RealReductiveGroup 𝔸 G`, a parabolic pair `P` of `R`, a
Hilbert representation `σ` of `M = ⁰Z_G(A)` and `ν ∈ 𝔞*_ℂ`, the space
`normalizedInductionSpace P σ ν` of the normalized induced representation
`normalizedInduction P σ ν` and the compact picture `normalizedInductionCompact P σ` are closed
subspaces of `L²(K, σ.Space)`, and restriction to `K` is the isometric inclusion
`normalizedInductionToCompact` of the first into the second (module `Induction`). By
`normalizedInductionSpace_eq_compact`, the first part of the proof `normalizedInductionStatement`
of `NormalizedInductionStatement` (module `InductionStatementProof`), the two subspaces are
equal. This module records:

* `normalizedInductionSpace_eq`: the space does not depend on `ν`;
* `normalizedInductionCompactEquiv`: the isometric equivalence of the space with the compact
  picture (Knapp 1986, Ch. VII, §1, printed p. 169), which is `normalizedInductionToCompact`.
-/

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

namespace ParabolicPair

variable (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
  (ν : P.ComplexDual)

/-- The space of the normalized induced representation does not depend on `ν`. -/
theorem normalizedInductionSpace_eq (ν' : P.ComplexDual) :
    P.normalizedInductionSpace σ ν = P.normalizedInductionSpace σ ν' :=
  (P.normalizedInductionSpace_eq_compact σ ν).trans
    (P.normalizedInductionSpace_eq_compact σ ν').symm

/-- **The compact picture** (Knapp 1986, Ch. VII, printed p. 169): restriction to `K` is an
isometric equivalence of the space of the normalized induced representation with the compact
picture `normalizedInductionCompact P σ`. -/
def normalizedInductionCompactEquiv :
    P.normalizedInductionSpace σ ν ≃ₗᵢ[ℂ] P.normalizedInductionCompact σ :=
  LinearIsometryEquiv.ofEq _ _ (P.normalizedInductionSpace_eq_compact σ ν)

@[simp]
theorem coe_normalizedInductionCompactEquiv (f : P.normalizedInductionSpace σ ν) :
    (P.normalizedInductionCompactEquiv σ ν f : Lp σ.Space 2 R.maximalCompactHaar) = f :=
  rfl

/-- The equivalence with the compact picture is the isometric inclusion
`normalizedInductionToCompact`. -/
theorem normalizedInductionCompactEquiv_toLinearIsometry :
    (P.normalizedInductionCompactEquiv σ ν).toLinearIsometry =
      P.normalizedInductionToCompact σ ν :=
  rfl

end ParabolicPair

end Langlands.RealReductive
