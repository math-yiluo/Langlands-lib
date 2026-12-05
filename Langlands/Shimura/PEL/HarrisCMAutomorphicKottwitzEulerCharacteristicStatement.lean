import Langlands.Representation.Smooth.QuotientDirectSumFixedVectors
import Langlands.Shimura.LevelHeckeScalarExtension
import Langlands.Shimura.Unitary.DivisionCondition
import Langlands.Shimura.Unitary.SimilitudeAutomorphicNormOneRestriction
import Langlands.Shimura.Unitary.SimilitudeAutomorphicCharacterCohomology

/-! # Kottwitz's Euler–Poincaré integrality for the automorphic forms of the Harris group

Kottwitz (1992), Lemma 4.2 (printed p. 660), with the integrality of `a(π_f)` (printed p. 657),
in the form of Hecke multiplicity spaces in the relative Lie algebra cohomology of the automorphic
forms on the similitude group `GG` of a Harris datum:

* `CMHarrisAutomorphicKottwitzEulerCharacteristicStatement`.

See `HarrisCMAutomorphicKottwitzEulerCharacteristicStatement.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra KottwitzReal
open Langlands.Shimura.LevelHecke
open Langlands.Cohomology (baseChangeRepresentation)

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

/-- **Kottwitz (1992), Lemma 4.2, for the automorphic forms of the Harris group**. Assume that
`A` is a division algebra, that `3 ≤ n` or there is a real place other than the distinguished
one, that `ρ` is irreducible over `K̄`, and that `π_f` is an admissible representation of
`GG(𝔸_f)` over `K`, irreducible over `K̄`. Then for every embedding `K → ℂ` and every compact
open subgroup `J` of `GG(𝔸_f)` there is an integer `a` with
`∑_{i ≤ 2(n - 1)} (-1)^i dim_ℂ Hom_{H(J)}((π_f ⊗_K ℂ)^J, M^i_J) = n · a`,
where `M^i_J` is the space of `J`-fixed vectors of
`⊕_χ H^i(𝔤_ℂ, K_∞; 𝒜_χ ⊗ W_{χ⁻¹})`, the sum running over the characters `χ` of the positive
real scalars, `𝒜_χ` the automorphic forms of central character `χ` and `W_{χ⁻¹}` the
complexified coefficient vectors of central character `χ⁻¹`
(`automorphicCharacterCohomologyAction`).

Origin. By the decomposition of the automorphic forms on the compact quotient,
`⊕_χ H^i(𝔤_ℂ, K_∞; 𝒜_χ ⊗ W_{χ⁻¹}) = ⊕_π m(π) H^i(𝔤_ℂ, K_∞; π_∞ ⊗ ξ) ⊗ π_f` with `ξ = ρ ⊗_K ℂ`
(Borel–Wallach, VII.5.1–5.2), so for `(π_f ⊗_K ℂ)^J ≠ 0` the alternating sum is
`∑_{π_∞} m(π_f ⊗ π_∞) ep(π_∞ ⊗ ξ)`, and it is `0` otherwise. Kottwitz's Lemma 4.2 (printed
p. 660, proved on p. 661, with Lemma 3.2, printed p. 659) gives
`∑_{π_∞} m(π_f ⊗ π_∞) ep(π_∞ ⊗ ξ) = N_∞ · a(π_f)` with `a(π_f)` an integer (printed p. 657) and
`N_∞ = |Π_∞⁰| · |π_0(G(ℝ)/Z(ℝ))|`. For the Harris signatures `|Π_∞⁰| = n`; when `3 ≤ n` or
there is a second real place, the signature at some real place is not balanced, so `G(ℝ)/Z(ℝ)`
is connected and `N_∞ = n`. -/
def CMHarrisAutomorphicKottwitzEulerCharacteristicStatement [Module.Finite K W] : Prop :=
  ∀ (_hdiv : D.IsDivision) (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (_hρ : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    [Algebra K ℂ] {V : Type} [AddCommGroup V] [Module K V]
    (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)
    (_hadm : Langlands.IsAdmissible πf)
    (_hirr : Representation.IsIrreducible
      ((Module.End.baseChangeHom K (AlgebraicClosure K) V).toMonoidHom.comp πf))
    (J : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints),
  ∃ a : ℤ, ∑ i : Fin (2 * (n - 1) + 1), (-1 : ℤ) ^ i.val *
      (Module.finrank ℂ (fixedVectors (baseChangeRepresentation ℂ πf) J.subgroup →ₗ[
          LevelHeckeAlgebra ℂ J.subgroup]
        quotientDirectSumFixedVectors (fun χ : positiveRealScalars →* ℂˣ =>
          D.automorphicCharacterCohomologyAction C (D.positiveRealScalarStabilizer C) χ
            (D.positiveRealScalarStabilizer_commute C) (D.positiveRealScalarStabilizer_ad C) ρ
            i.val) J.subgroup) : ℤ) =
    (n : ℤ) * a

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
