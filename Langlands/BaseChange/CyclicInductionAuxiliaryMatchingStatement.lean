import Langlands.BaseChange.CyclicInductionTransfer
import Langlands.ClassFieldTheory.Local.Norms
import Langlands.JacquetLanglands.RegularElliptic
import Langlands.Representation.Classification.Supercuspidal
import Langlands.Representation.Hecke.CentralCharacterTest
import Langlands.Representation.MatrixCoefficient.Definitions
import Langlands.Representation.Smooth.Contragredient.Definitions
import Langlands.Representation.Unramified.HeckeOperators

/-!
# A matched pair of supercuspidal tests for cyclic automorphic induction

Henniart–Herb, Theorem 7.9 (printed p. 172) and Appendix A.1–A.5 (pp. 185–189).
For an unramified cyclic extension `E/F` of p-adic fields, a pair of tests on
`GL_{md}(F)` and `GL_m(E)` has matching `κ`-orbital integrals. Each test is a
finite linear combination of supercuspidal coefficients, has the indicated
central character on `Fˣ`, and is supported at elements regular elliptic in
`GL_{md}(F)`. At some such element in `GL_m(E)`, the matching integrals are
nonzero. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Correspondence Langlands.Unramified Langlands.QuotientIntegration
open Langlands.Hecke Langlands.JacquetLanglands Langlands.TraceFormula MeasureTheory

universe u v uV uW

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- The finite linear combinations of smooth-dual coefficients of irreducible
supercuspidal representations of `GL_n(K)`. -/
def supercuspidalMatrixCoefficientSpan (K : Type u) [Field K] [TopologicalSpace K]
    (n : ℕ) : Submodule ℂ (GeneralLinear n K → ℂ) :=
  Submodule.span ℂ {f | ∃ (A : GeneralLinear.SupercuspidalRep.{u, uV} (F := K) (n := n))
    (w : A.obj) (ℓ : SmoothDual A.obj.representation),
    f = matrixCoefficient A.obj.representation ℓ.val w}

/-- The local tests in Henniart–Herb 7.9 are locally constant, compactly supported modulo
the image of the scalar map `z`, transform by the inverse of `χ` there, and belong to the
span of supercuspidal coefficients. -/
def IsInductionAuxiliaryTest {F : Type u} [Field F] {K : Type v} [Field K]
    [TopologicalSpace K] {n : ℕ}
    (z : Fˣ →* GeneralLinear n K) (χ : Fˣ →* Circle) (f : GeneralLinear n K → ℂ) : Prop :=
  f ∈ supercuspidalMatrixCoefficientSpan.{v, uV} K n ∧
    IsLocallyConstant f ∧ IsCompact (CentralCharacterTest.quotientSupport z.range f) ∧
    ∀ a g, f (z a * g) = (χ a : ℂ)⁻¹ * f g

/-- Henniart–Herb, Theorem 7.9, for a cyclic unramified extension of p-adic fields.
The tests have central characters `χ · κ^(md(d-1)/2)` on `GL_{md}(F)` and `χ` on
the common scalar subgroup of `GL_m(E)`. They are supercuspidal coefficient
sums with regular elliptic support and matching, nonzero orbital integrals. -/
def CyclicInductionAuxiliaryMatchingStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [FiniteDimensional F.Carrier E.Carrier]
    (σ₀ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (d m : ℕ),
    IsCyclicAlgebra σ₀ d → 0 < m →
    E.canonicalTopologicalData.ramificationIndex =
      F.canonicalTopologicalData.ramificationIndex →
    ∀ (κ : F.Carrierˣ →* Circle), κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier →
    ∀ (b : Module.Basis (Fin d) F.Carrier E.Carrier) (e₀ : E.Carrier), e₀ ≠ 0 →
      σ₀ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
    ∀ (χ : SmoothUnitaryCharacter F.Carrierˣ),
    ∀ (μG : Measure (GeneralLinear (m * d) F.Carrier)) [μG.IsHaarMeasure]
      (μH : Measure (GeneralLinear m E.Carrier)) [μH.IsHaarMeasure],
      ∃ (φ : GeneralLinear (m * d) F.Carrier → ℂ) (f : GeneralLinear m E.Carrier → ℂ),
        IsInductionAuxiliaryTest.{u, u, uV} GeneralLinear.scalar
          (χ.toMonoidHom * κ ^ (m * d * (d - 1) / 2)) φ ∧
        IsInductionAuxiliaryTest.{u, v, uW}
          (GeneralLinear.scalar.comp (Units.map (algebraMap F.Carrier E.Carrier).toMonoidHom))
          χ.toMonoidHom f ∧
        (∀ g, φ g ≠ 0 → IsRegularElliptic g) ∧
        (∀ h, f h ≠ 0 → IsRegularElliptic (restrictionEmbedding b m h)) ∧
        AreKappaMatching b κ σ₀ e₀ μG μH φ f ∧
        ∃ γ : GeneralLinear m E.Carrier, IsRegularElliptic (restrictionEmbedding b m γ) ∧
          ∃ (μT : Measure (glCentralizer γ)) (_ : μT.IsHaarMeasure)
            (_ : μT.IsMulRightInvariant) (ν : Measure (LeftQuotient (glCentralizer γ))),
            IsCompatible (glCentralizer γ) μH μT ν ∧ orbitalIntegral γ ν f ≠ 0

end Langlands.BaseChange
