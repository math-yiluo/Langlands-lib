import Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductBasic
import Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductBasicStatement
import Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductConvergenceStatement

/-! # The basic properties of the regularized Levi integrals from common convergence

Lapid 2011, §5.2 (p.320) and §7 (p.324), after Jacquet–Lapid–Rogawski 1999, §12 (pp.207–208).
This module proves `LeviRegularizedTruncatedInnerProductBasicStatement`, the basic properties of
the weighted adelic version of the `K`-average of Lapid's norm-one Levi integral `I^{M_Q}`, from
`LeviTwistedTruncatedInnerProductCommonConvergenceStatement`. The latter says that the integrals
for finitely many pairs of automorphic forms converge absolutely on a common nonempty set of
parameters, open in linear coordinates.

* Clauses 1–3 (uniqueness of the value, openness and holomorphy, the value of the convergent
  integral) hold without any hypothesis. They are the theorems
  `ArthurTruncation.regularizedLeviTruncatedInnerProduct_eq`,
  `ArthurTruncation.isOpen_preimage_setOf_hasRegularizedLeviTruncatedInnerProduct`,
  `ArthurTruncation.isHolomorphicInCoordinatesOn_regularizedLeviTruncatedInnerProduct` and
  `ArthurTruncation.hasRegularizedLeviTruncatedInnerProduct_of_convergent`.
* Clause 4 (sesquilinearity) is
  `ArthurTruncation.hasRegularizedLeviTruncatedInnerProduct_linearCombination_of_isAutomorphicOn`.
  It is applied to the common convergence set that the convergence statement provides for the
  two families of forms.

These theorems ask for an s-finite Haar measure `μM` on `M_Q(𝔸)`. A Haar measure there is
σ-finite, because `M_Q(𝔸)` is σ-compact. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces

/-- **Basic properties of the weighted regularized Levi integral from common convergence.**
If, for finitely many pairs of automorphic forms, the integrals defining the weighted
`leviTwistedTruncatedInnerProduct` converge absolutely on a common
nonempty set of parameters open in linear coordinates, then
`LeviRegularizedTruncatedInnerProductBasicStatement` holds. -/
theorem leviRegularizedTruncatedInnerProductBasic_of_commonConvergence
    (hconv : LeviTwistedTruncatedInnerProductCommonConvergenceStatement) :
    LeviRegularizedTruncatedInnerProductBasicStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν 𝓕 D hρ K hKmax hK₀ hKS hKpos N d rho hsmooth hrho Kinf
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨c₀, hconv⟩ := hconv F G T i ν hG hi hν D hρ K hKmax hK₀ hKS hKpos rho hsmooth hrho
  refine ⟨c₀, fun S μM hμM n e β hβ hβc x x' Tp => ?_⟩
  have hSQ : S.1 ⊆ simpleFinset ν hG hi := Finset.mem_powerset.mp S.2
  have : SFinite μM := inferInstance
  refine ⟨fun φ ψ hφ hψ => ⟨?_, ?_, ?_, ?_⟩, fun hTp m m' φs ψs hφ hψ c c' ω₀ v hv => ?_⟩
  · exact fun ω₀ v h =>
      regularizedLeviTruncatedInnerProduct_eq hG hi hν D hK₀ hρ μM Tp e β x x' hSQ φ ψ h
  · exact fun k c => isOpen_preimage_setOf_hasRegularizedLeviTruncatedInnerProduct hG hi D hK₀
      hρ μM Tp e β x x' φ ψ k c
  · exact isHolomorphicInCoordinatesOn_regularizedLeviTruncatedInnerProduct hG hi hν D hK₀ hρ μM
      Tp e β x x' hSQ φ ψ
  · exact fun ω₀ W h₁ hWo hω₀ hW =>
      hasRegularizedLeviTruncatedInnerProduct_of_convergent hG hi hν D hK₀ hρ μM Tp e β x x' hSQ
        φ ψ h₁ hWo hω₀ hW
  · obtain ⟨W, hWo, hWne, hW⟩ := hconv S μM hμM n e β hβ hβc x x' Tp hTp m m' φs ψs hφ hψ
    exact hasRegularizedLeviTruncatedInnerProduct_linearCombination_of_isAutomorphicOn hG hi hν
      D hK₀ hρ μM Tp e β x x' hSQ hsmooth Kinf rho φs ψs hφ hψ c c' hv hWo hWne hW

end Langlands.Global
