import Langlands.Shimura.PEL.HarrisTaylorCMBettiGroupComparison
import Langlands.Shimura.PEL.HarrisTaylorCMCentralRestoration
import Langlands.Shimura.PEL.HarrisTaylorCMMatsushimaInputs
import Langlands.Shimura.PEL.HarrisTaylorCMCompactComponentsProof
import Langlands.Shimura.PEL.HarrisTaylorCMBettiGroupComparisonProof
import Langlands.Shimura.PEL.HarrisTaylorCMCentralWeightsProof
import Langlands.Shimura.PEL.HarrisTaylorCMCentralRestorationProof
import Langlands.Shimura.Unitary.HarrisUnitaryMatsushimaSpectrum
import Langlands.Shimura.Unitary.HarrisUnitarySmoothCohomologyComparison
import Langlands.Shimura.Unitary.HarrisUnitaryMatsushimaReduction
import Langlands.Shimura.Unitary.HarrisUnitarySmoothProjection
import Langlands.Shimura.Unitary.HarrisUnitarySmoothSeparationReduction
import Langlands.Shimura.Unitary.HarrisUnitarySmoothCompletenessProof
import Langlands.Shimura.Unitary.HarrisUnitarySmoothCohomologyFinite
import Langlands.Shimura.Unitary.HarrisUnitaryHarishChandraProof

/-! # Matsushima's formula on the Harris CM tower: the nonvanishing consequence

`cmHarrisBettiMatsushima` proves `CMHarrisBettiMatsushimaStatement`: for a division algebra `A`,
a nonzero Betti cohomology group `H^i(Sh_U(ℂ), 𝒲)` gives an irreducible admissible essentially
unitarizable `(𝔤, K_∞)`-module with nonzero relative cohomology in degree `i` against the
complexified coefficients (Borel–Wallach VII.2, VII.5.1–5.2 and I.5.1, as used by Kottwitz
1992, p. 655).

The proof is componentwise. `cmHarrisBettiMatsushima_of_prerequisites` derives the assertion
from six statements: the compact norm-one components, the Betti/group-cohomology comparison,
the comparison of lattice cohomology with smooth relative cohomology, the spectral
decomposition of the norm-one quotient, the integral central weights of the coefficients and
the restoration of the split central direction. `cmHarrisBettiMatsushima` supplies their proofs;
the spectral decomposition comes from `harrisUnitaryMatsushimaSpectrum_of_inputs` with the
smooth-projection, Harish-Chandra, finiteness and separation inputs, separation being derived
from completeness. See `HarrisTaylorCMBettiMatsushimaProof.md`.
-/

noncomputable section

open NumberField _root_.Algebra Langlands.Archimedean Langlands.QuotientIntegration
open scoped Classical TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (U : SmallCMLevel D)

private local instance : Fintype (E →+* ℝ) := Fintype.ofFinite _

/-- The component charts, coefficient comparison, and norm-one spectral calculation imply
the Betti nonvanishing assertion after the split-central scalar is restored. -/
theorem cmHarrisBettiMatsushima_of_prerequisites
    (hcomponents : CMHarrisCompactComponentsStatement D C U)
    (hbetti : CMHarrisBettiGroupCohomologyStatement D C ρ U)
    (hsmooth : HarrisUnitarySmoothGroupCohomologyStatement n (E →+* ℝ) C.distinguished)
    (hspectrum : HarrisUnitaryMatsushimaSpectrumStatement n (E →+* ℝ) C.distinguished)
    (hcoefficients : CMHarrisCoefficientCentralWeightsStatement D C ρ)
    (hcentral : HarrisCentralCohomologyRestorationStatement n (E →+* ℝ) C.distinguished) :
    CMHarrisBettiMatsushimaStatement D C ρ U := by
  intro _ hdiv _ i hnonzero
  have hn := C.rank_gt_one
  have hp : 0 < n := by omega
  have : Nontrivial (cmHarrisBettiCohomology D C ρ U i) := hnonzero
  obtain ⟨S⟩ := hcomponents hdiv
  obtain ⟨a, ha⟩ := cmHarrisGroupCohomology_nontrivial_of_betti D C ρ U hbetti S i
  let Δ := cmHarrisComponentLattice D C U (S.archimedean a) (S.finiteAdelic a)
  have hdisc : DiscreteTopology Δ := S.discrete a
  have hcompact : CompactSpace (LeftQuotient Δ) := S.compact a
  obtain ⟨ξ, hξ, hweights⟩ := hcoefficients
  let τ₁ := cmHarrisUnitaryCoefficientRep D C ρ
  let ξ₁ := ξ.comp (harrisUnitaryLieInclusion n (E →+* ℝ))
  have hξ₁ : IsHarrisUnitaryDifferential τ₁ ξ₁ := hξ.unitary
  obtain ⟨πS, hπS, hcomparison⟩ := hsmooth hn Δ hdisc hcompact
  obtain ⟨e⟩ := hcomparison (ℂ ⊗[K] W) τ₁ ξ₁ hξ₁ i
  have : Nontrivial (groupCohomology (Rep.of (τ₁.comp Δ.subtype)) i) := ha
  have := e.injective.nontrivial
  obtain ⟨V, hAddV, hModuleV, πK, πV, hgk, hirr, hadm, hunit, hcoh⟩ :=
    harrisUnitaryMatsushimaSpectrum_nontrivial n (E →+* ℝ) C.distinguished (Δ := Δ) (π := πS)
      hspectrum hn hdisc hcompact hπS τ₁ ξ₁ hξ₁ i
  let _ : AddCommGroup V := hAddV
  let _ : Module ℂ V := hModuleV
  obtain ⟨_, _, hrestoration⟩ := hcentral hp
  obtain ⟨hproperties, hcohomology⟩ := hrestoration V πK πV hgk hunit
  obtain ⟨m, hm⟩ := hcohomology (ℂ ⊗[K] W) (cmHarrisRealCoefficientRep D C ρ) ξ
    hξ hweights i hcoh
  exact ⟨V, hAddV, hModuleV, harrisCentralTwistCompact hp m πK, harrisCentralTwistLie m πV, ξ,
    (hproperties m).1, harrisCentralTwist_irreducible hp m πK πV hirr,
    harrisCentralTwist_admissible hp m πK hadm, (hproperties m).2, hξ, hm⟩

/-- **Matsushima's formula on the Harris CM tower, nonvanishing consequence**
(Borel–Wallach VII.2, VII.5.1–5.2 and I.5.1; Kottwitz 1992, p. 655): for finite-dimensional
`W`, a division algebra `A` and an embedding `K → ℂ`, a nonzero `H^i(Sh_U(ℂ), 𝒲)` gives an
irreducible admissible essentially unitarizable `(𝔤, K_∞)`-module `π` with
`H^i(𝔤, K_∞; π ⊗ (ℂ ⊗_K W)) ≠ 0`. -/
theorem cmHarrisBettiMatsushima : CMHarrisBettiMatsushimaStatement D C ρ U :=
  cmHarrisBettiMatsushima_of_prerequisites D C ρ U (cmHarrisCompactComponents D C U)
    (cmHarrisBettiGroupCohomology D C ρ U)
    (harrisUnitarySmoothGroupCohomology n (E →+* ℝ) C.distinguished)
    (harrisUnitaryMatsushimaSpectrum_of_inputs
      (harrisUnitarySmoothProjection_preservesSmooth n (E →+* ℝ) C.distinguished)
      (harrisUnitaryHarishChandra n (E →+* ℝ) C.distinguished)
      (harrisUnitarySmoothCohomologyFinite n (E →+* ℝ) C.distinguished)
      (harrisUnitarySmoothSeparation_of_completeness
        (harrisUnitarySmoothCompleteness n (E →+* ℝ) C.distinguished)))
    (cmHarrisCoefficientCentralWeights D C ρ)
    (harrisCentralCohomologyRestoration n (E →+* ℝ) C.distinguished)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
