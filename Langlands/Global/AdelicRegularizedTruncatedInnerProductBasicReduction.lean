import Langlands.Global.AdelicRegularizedTruncatedInnerProductBasic
import Langlands.Global.AdelicRegularizedTruncatedInnerProductBasicStatement
import Langlands.Global.AdelicRegularizedTruncatedInnerProductConvergenceStatement

/-! # The basic properties of `I_P` from common convergence

Lapid 2011, §5.2 (p.320), after Jacquet–Lapid–Rogawski 1999. This module proves
`RegularizedTruncatedInnerProductBasicStatement`, the basic properties of the regularized
inner product `I_P(φ, ψ, τ̂_P, T, ω)`, from `TwistedTruncatedInnerProductCommonConvergenceStatement`.
The latter gives a threshold for `T` above which the integrals for finitely many pairs of
automorphic forms converge absolutely on a common nonempty set open in linear coordinates.

* Clauses 1–3 hold for every `T` by the theorems
  `ArthurTruncation.regularizedTruncatedInnerProduct_eq`,
  `ArthurTruncation.isOpen_preimage_setOf_hasRegularizedTruncatedInnerProduct`,
  `ArthurTruncation.isHolomorphicInCoordinatesOn_regularizedTruncatedInnerProduct` and
  `ArthurTruncation.hasRegularizedTruncatedInnerProduct_of_convergent`. For agreement on an
  open convergence set, the last theorem uses an existing continuation value somewhere.
* Clause 4 (sesquilinearity) is
  `ArthurTruncation.hasRegularizedTruncatedInnerProduct_linearCombination_of_isAutomorphicOn`.
  It uses a value for every input pair at the chosen parameter and the common convergence set
  supplied by the hypothesis for `T` above the threshold. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces

/-- **Lapid 2011, §5.2 (p.320): the basic properties of the regularized inner product `I_P`,
from common convergence.** If, for finitely many pairs of automorphic forms, the integrals
defining `I_P(φ_a, ψ_b, τ̂_P, T, ω)` converge absolutely on a common nonempty set of parameters
open in linear coordinates, then `RegularizedTruncatedInnerProductBasicStatement` holds. -/
theorem regularizedTruncatedInnerProductBasic_of_commonConvergence
    (hconv : TwistedTruncatedInnerProductCommonConvergenceStatement) :
    RegularizedTruncatedInnerProductBasicStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν 𝓕 D hρ K hKmax hK₀ hKS hKpos N d rho hsmooth hrho μ₁
    hμ₁ Kinf
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨c₀, hconv⟩ := hconv F G T i ν hG hi hν D hρ K hKmax hK₀ hKS hKpos rho hsmooth hrho μ₁
    hμ₁
  refine ⟨c₀, fun SP hSP Tp => ?_⟩
  refine ⟨fun φ ψ hφ hψ => ⟨?_, ?_, ?_, ?_⟩, fun hTp m m' φs ψs hφ hψ c c' ω₀ v hv => ?_⟩
  · exact fun ω₀ v h => regularizedTruncatedInnerProduct_eq hG hi hν D hK₀ hρ μ₁ hSP Tp φ ψ h
  · exact fun n e =>
      isOpen_preimage_setOf_hasRegularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SP Tp φ ψ n e
  · exact isHolomorphicInCoordinatesOn_regularizedTruncatedInnerProduct hG hi hν D hK₀ hρ μ₁ hSP
      Tp φ ψ
  · exact fun ω₀ W h₁ hWo hω₀ hW =>
      hasRegularizedTruncatedInnerProduct_of_convergent hG hi hν D hK₀ hρ μ₁ hSP Tp φ ψ h₁ hWo
        hω₀ hW
  · obtain ⟨W, hWo, hWne, hW⟩ := hconv SP hSP Tp hTp m m' φs ψs hφ hψ
    exact hasRegularizedTruncatedInnerProduct_linearCombination_of_isAutomorphicOn hG hi hν D
      hK₀ hρ μ₁ hSP Tp hsmooth Kinf rho φs ψs hφ hψ c c' hv hWo hWne hW

end Langlands.Global
