import Langlands.Representation.Smooth.QuotientDirectSumFixedVectors
import Langlands.Shimura.LevelHeckeScalarExtension
import Langlands.Shimura.Unitary.DivisionCondition
import Langlands.Shimura.Unitary.SimilitudeAutomorphicNormOneRestriction
import Langlands.Shimura.Unitary.SimilitudeAutomorphicCharacterCohomology
import Langlands.Shimura.PEL.HarrisAutomorphicMultiplicity

/-! # Matsushima's formula for the Hecke multiplicities of Harris automorphic forms

For the Harris similitude group of a division algebra, the Hecke multiplicity of an irreducible
admissible finite part `π` in the `J`-fixed vectors of the relative Lie algebra cohomology of
the automorphic forms is `∑_{π_∞} m(π ⊗ π_∞) dim H^i(𝔤_ℂ, K_∞; π_∞ ⊗ ξ)`:

* `CMHarrisAutomorphicMatsushimaHeckeStatement`.

See `HarrisCMAutomorphicMatsushimaHeckeStatement.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra KottwitzReal
open Langlands.Shimura.LevelHecke

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

/-- **Matsushima's formula at level `J` for the Hecke multiplicity of an irreducible finite
part.** Assume the Harris rank alternative. Let `A` be a division algebra, `K → ℂ` an
embedding, `ρ` irreducible over `ℂ` with
central character `χ` on the real centre `Z(ℝ)`, and `π` an irreducible admissible complex
representation of `GG(𝔸_f)` with a nonzero vector fixed by the compact open subgroup `J`. Then
there is a finite family `P j` of real representations of `GG(ℝ)`, unitary on the norm-one
slice and pairwise infinitesimally inequivalent, each with central character `χ⁻¹` and the
infinitesimal character
of the contragredient of `ρ`, containing up to infinitesimal equivalence every such
representation of nonzero automorphic multiplicity `m(π ⊗ P)`, such that in every degree `i`
`dim_ℂ Hom_{H(J)}(π^J, M^i_J) = ∑_j m(π ⊗ P j) · dim_ℂ H^i(𝔤_ℂ, K_∞; P j ⊗ ξ)`, where
`H(J) = LevelHeckeAlgebra ℂ J.subgroup`, `M^i_J` is the space of `J`-fixed vectors of
`⊕_χ' H^i(𝔤_ℂ, K_∞; 𝒜_χ' ⊗ W_{χ'⁻¹})` (the sum over the characters `χ'` of the positive real
scalars, as in `CMHarrisAutomorphicKottwitzEulerCharacteristicStatement`) and `ξ = ℂ ⊗_K W`.

Origin: Kottwitz (1992), printed p. 655, Matsushima's formula
`W^i(π_f) ⊗ ℂ ≅ ⊕_{π_∞} m(π_f ⊗ π_∞) H^i(𝔤, K_∞; π_∞ ⊗ ξ)`, from the discrete decomposition
of the automorphic forms on the compact quotient (Borel–Wallach, VII.5.1–5.2), together with
`dim Hom_{H(J)}(π^J, π'^J) = 1` or `0` according as `π' ≅ π` or not for irreducible admissible
`π'`. -/
def CMHarrisAutomorphicMatsushimaHeckeStatement [Module.Finite K W] : Prop :=
  ∀ (_hdiv : D.IsDivision) (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    [Algebra K ℂ] (_hρ : IsIrreducibleCoefficient D ρ)
    (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)
    (_hχ : HasCentralCharacter D.rationalInvolution (D.coefficientRepresentation ρ) χ)
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (π : Representation ℂ D.rationalInvolution.FiniteAdelicPoints U)
    (_hadm : Langlands.IsAdmissible π) (_hirr : π.IsIrreducible)
    (J : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints)
    (_hJ : fixedVectors π J.subgroup ≠ ⊥),
  ∃ (r : ℕ) (P : Fin r → RealRepresentation.{0,0,0,0} D C),
    (Pairwise fun j k => ¬ (P j).IsInfinitesimallyEquivalent (P k)) ∧
    (∀ j, (P j).IsUnitaryOnNormOne ∧
      HasCentralCharacter D.rationalInvolution (P j).linearAction χ⁻¹ ∧
      HasDualInfinitesimalCharacter D C ρ (P j)) ∧
    (∀ Q : RealRepresentation.{0,0,0,0} D C,
      HasCentralCharacter D.rationalInvolution Q.linearAction χ⁻¹ →
      HasDualInfinitesimalCharacter D C ρ Q → automorphicMultiplicity D C Q π ≠ 0 →
      ∃ j, Q.IsInfinitesimallyEquivalent (P j)) ∧
    ∀ i : ℕ,
      Module.finrank ℂ (fixedVectors π J.subgroup →ₗ[LevelHeckeAlgebra ℂ J.subgroup]
        quotientDirectSumFixedVectors (fun χ' : positiveRealScalars →* ℂˣ =>
          D.automorphicCharacterCohomologyAction C (D.positiveRealScalarStabilizer C) χ'
            (D.positiveRealScalarStabilizer_commute C) (D.positiveRealScalarStabilizer_ad C) ρ
            i) J.subgroup) =
        ∑ j, automorphicMultiplicity D C (P j) π *
          Module.finrank ℂ (relativeCohomology D C ρ (P j) i)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
