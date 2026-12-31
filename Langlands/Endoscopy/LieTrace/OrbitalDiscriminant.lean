import Langlands.Endoscopy.Weighted.HyperspecialUnit
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-! # The Lie algebra discriminant on singular orbits -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open Weighted LieAlgebra

universe u v

/-- Determinant of the adjoint endomorphism on the quotient by its Fitting
null component. This uses the centralizer of the semisimple part. -/
def orbitalDiscriminant (F : Type u) [Field F] {L : Type v} [LieRing L]
    [LieAlgebra F L] (X : L) : F :=
  let A := ad F L X
  let W := A.maxGenEigenspace 0
  LinearMap.det (W.mapQ W A (A.genEigenspace_mem_invtSubmodule 0 ⊤))

/-- Nonvanishing, homogeneity, agreement with the usual regular normalization
and the quotient formula for a commuting Jordan decomposition. -/
def OrbitalDiscriminantStatement : Prop :=
  ∀ (F : Type u) [Field F] {L : Type v} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] (X : L),
    let A := ad F L X
    let W := A.maxGenEigenspace 0
    orbitalDiscriminant F X ≠ 0 ∧
    (∀ c : F, c ≠ 0 → orbitalDiscriminant F (c • X) =
      c ^ Module.finrank F (L ⧸ W) * orbitalDiscriminant F X) ∧
    (lieDiscriminant F X ≠ 0 → orbitalDiscriminant F X = lieDiscriminant F X) ∧
    ∀ S : L, (ad F L S).IsSemisimple → ⁅X, S⁆ = 0 → IsNilpotent (ad F L (X - S)) →
      let Z := LinearMap.ker (ad F L S)
      W = Z ∧ ∃ h : Z ≤ Z.comap A,
        orbitalDiscriminant F X = LinearMap.det (Z.mapQ Z A h)

end Langlands.Endoscopy.LieTrace
