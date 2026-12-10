import Langlands.MathlibBase
import Langlands.Geometry.LambdaAdicWeilSheaf

/-! # Inputs of purity for a lisse reduction system on a smooth proper scheme

`SmoothProperLisseSystemPurityStatement` (module `Langlands.Geometry.EtaleSmoothProperPurity`;
Deligne, *La conjecture de Weil. II*, Corollaire 3.3.6, printed p. 206) follows the deduction of
the note `notes/geometry/lambda-adic-weil-sheaf-bridge.md`, section *Deduction of the two purity
statements*: move from the square `(Ω, pr, s)` of the statement to the package's geometric fibre
`X̄ = X₀ ×_k AlgebraicClosure k`, take comparison data `D` and Weil sheaf data `W` for the system,
transport pointwise purity to punctual purity of the Weil sheaf, apply the package's purity
theorem for lisse Weil sheaves, and come back to the eigenvalues of the Frobenius operator
through the cohomology compatibility (C) of `W`, the extension of scalars along the coefficient
presentation and the pure eigenvalue criterion.

Besides the five statements of `Langlands.Geometry.LambdaAdicComparison` and
`Langlands.Geometry.LambdaAdicWeilSheaf` that the deduction uses, it needs two facts that are not
in those modules:

* `SmoothLisseWeilSheafPurityStatement`: the package's purity theorem
  `AlgebraicGeometry.WeilSheaf.isPureOfWeightOver_cohomology_of_isLisse` for a smooth proper
  scheme over a finite field without the hypothesis of pure relative dimension;
* `CoefficientPresentationExistenceStatement`: a complete discrete valuation ring of
  characteristic zero with finite residue field of characteristic `ℓ` has a coefficient
  presentation in `ℚ̄_ℓ`.

`SmoothProperPurityReductionStatement` states that the seven inputs imply
`SmoothProperLisseSystemPurityStatement`. The module states these propositions and proves none of
them.
-/

noncomputable section

namespace Langlands.Geometry.EtaleSmoothProperPurity

open _root_.AlgebraicGeometry CategoryTheory
open LambdaAdicRealization LambdaAdicWeilSheaf

universe u wX wR

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-- **Purity of the cohomology of a lisse pure Weil sheaf on a smooth proper scheme**
(Deligne, *La conjecture de Weil. II*, Corollaire 3.3.6, printed p. 206, proper case, in the
package's language and in the fixed-embedding form of (1.2.6), printed p. 154). Let `X` be smooth and proper over the finite field `k₀`, `ℓ ≠ char k₀` a prime and `F`
a lisse Weil sheaf on `X` with `ℚ̄_ℓ`-coefficients that is punctually `ι`-pure of weight `w` for
an embedding `ι : ℚ̄_ℓ →+* ℂ`. Then for every degree `i` the Frobenius module `Hⁱ(X ⊗ k̄₀, F)`
is `ι`-pure of weight `w + i` over `k₀`.

The package proves this as `AlgebraicGeometry.WeilSheaf.isPureOfWeightOver_cohomology_of_isLisse`
when `X` is smooth of pure relative dimension `d`. A smooth morphism has locally constant
relative dimension, so `X` is the disjoint union of finitely many open and closed subschemes of
pure relative dimension, and the cohomology of `F` is the direct sum of the cohomologies of its
restrictions. -/
def SmoothLisseWeilSheafPurityStatement : Prop :=
  ∀ (k₀ : Type u) [Field k₀] [Finite k₀] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k₀ ≠ ℓ)]
    (X : Scheme.{u}) [X.Over (Spec (.of k₀))] [IsProper (X ↘ Spec (.of k₀))]
    [Smooth (X ↘ Spec (.of k₀))] (F : WeilSheaf k₀ ℓ X), F.IsLisse →
  ∀ (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ), F.IsPunctuallyPureOfWeight ι w →
    ∀ i : ℤ, (F.cohomology i).IsPureOfWeightOver k₀ ι (w + i)

/-- **Coefficient presentations exist.** Let `𝒪` be a complete discrete valuation ring of
characteristic zero with finite residue field of characteristic `ℓ`, and `K` its fraction field.
Then there is a coefficient presentation `CoefficientPresentation ℓ 𝒪 K`: a finite extension `E`
of `ℚ_ℓ` inside `ℚ̄_ℓ = PadicAlgCl ℓ` with compatible ring isomorphisms `K ≃ E` and
`𝒪 ≃ 𝒪_E`, where `𝒪_E` is the ring of elements of `E` of norm at most `1`.

The field `K` is a finite extension of `ℚ_ℓ`, since `𝒪` is a finite free `ℤ_ℓ`-module; an
embedding of `K` into the algebraically closed field `ℚ̄_ℓ` over `ℚ_ℓ` carries `𝒪`, the integral
closure of `ℤ_ℓ` in `K`, onto the ring of elements of norm at most `1` of its image. -/
def CoefficientPresentationExistenceStatement : Prop :=
  ∀ (𝒪 : Type u) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [CharZero 𝒪]
    [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪] [Finite (IsLocalRing.ResidueField 𝒪)]
    (K : Type u) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (ℓ : ℕ) [Fact ℓ.Prime], ℓ = ringChar (IsLocalRing.ResidueField 𝒪) →
    Nonempty (CoefficientPresentation ℓ 𝒪 K)

/-- **The deduction of purity for a lisse reduction system.** The comparison
(`LambdaAdicComparisonStatement`), the Weil sheaf of a lisse reduction system
(`LambdaAdicWeilSheafStatement`), the independence of the geometric fibre
(`GeometricFibreIndependenceStatement`), the transport of pointwise purity
(`PointwisePurityTransportStatement`), the pure eigenvalue criterion
(`PureEigenvalueWeilNumberStatement`), the existence of coefficient presentations
(`CoefficientPresentationExistenceStatement`) and purity for lisse Weil sheaves on smooth proper
schemes (`SmoothLisseWeilSheafPurityStatement`) imply `SmoothProperLisseSystemPurityStatement`.

The universes are those of the deduction: the derived categories of étale sheaves on the
package's geometric fibre are the standard ones, in universe `u + 1`, and the derived category of
`𝒪`-modules is the one of the target statement. -/
def SmoothProperPurityReductionStatement : Prop :=
  LambdaAdicComparisonStatement.{u, u + 1, u + 1, wR} →
  LambdaAdicWeilSheafStatement.{u, u + 1, u + 1, wR} →
  GeometricFibreIndependenceStatement.{u, wX, u + 1, wR} →
  PointwisePurityTransportStatement.{u, u + 1, u + 1, wR} →
  PureEigenvalueWeilNumberStatement →
  CoefficientPresentationExistenceStatement.{u} →
  SmoothLisseWeilSheafPurityStatement.{u} →
  SmoothProperLisseSystemPurityStatement.{u, wX, wR}

end Langlands.Geometry.EtaleSmoothProperPurity
