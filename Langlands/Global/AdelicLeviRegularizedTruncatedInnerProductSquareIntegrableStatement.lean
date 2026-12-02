import Langlands.Global.AdelicLeviRegularizedTruncatedInnerProduct
import Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement

/-! # The regularized Levi integral of square-integrable forms is their inner product

Lapid 2011, §5.2 (p.320), after Jacquet–Lapid–Rogawski 1999: for `T` sufficiently regular in the
positive chamber, if `φ` and `ψ` are square-integrable automorphic forms, the regularized integral
`I(φ, ψ, T, ω)` is holomorphic near `ω = 0`, and its value at `ω = 0` is the inner product
`∫ φ · conj ψ`, independently of `T`. The proposition
`LeviRegularizedTruncatedInnerProductSquareIntegrableStatement` states this for the Levi component
`M_Q` of a standard parabolic subgroup `Q`, for forms `φ`, `ψ ∈ A^2_Q` twisted by parameters `λ`,
`λ' ∈ X^*(Q) ⊗ ℂ`: the regularized Levi integral `∫_K I^{M_Q}(φ_λ(· k), ψ_{λ'}(· k), T, 0) dk`
(`HasRegularizedLeviTruncatedInnerProduct`) has the value `(φ, ψ)_Q` (`inducedInnerProduct`) for
`T` beyond a threshold. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces

/-- **Lapid 2011, §5.2 (p.320); Jacquet–Lapid–Rogawski 1999: the regularized Levi integral of
square-integrable forms at `ω = 0` is their inner product.**

For every number field `F`, connected reductive `G`, maximal split torus `i`, generic cocharacter
`ν`, reflection data `D`, comparison `hρ`, subgroup `K` of `G(𝔸)` with the four conditions of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`, closed matrix embedding `rho`, smooth
structure `hsmooth` and commutator datum `hcalc` (`AdelicDifferentialCommutator`), there is a
threshold `c₀` with the following property. For every standard parabolic subgroup `Q` (indexed
by `S`, `Δ_0^Q = S.roots`), Haar measure `μ_M` on `M_Q(𝔸)`, linear isomorphism
`e : ℝⁿ ≃ X^*(Q) ⊗ ℝ`, continuous compactly supported weight `β` on `ℝⁿ`, forms
`φ`, `ψ ∈ A^2_Q` (`IsSquareIntegrableInducedForm`), parameters `λ`, `λ' ∈ X^*(Q) ⊗ ℂ` and
`T ∈ 𝔞_0` with `c₀ < α(T)` for all simple relative roots `α`: the inner product `(φ, ψ)_Q = inducedInnerProduct` (with the weight `β`) is a value at
`ω = 0` of the meromorphic continuation of the Levi integral of the twisted forms
`φ_λ = (hK S).parameterTwist φ λ`, `ψ_{λ'} = (hK S).parameterTwist ψ λ'`
(`φ_λ(g) = φ(g) e^{⟨λ, H_Q(g)⟩}`) with the `A_Q`-central exponents `λ + ρ_Q`, `λ' + ρ_Q`
(`ρ_Q = halfModulusParameter`): `HasRegularizedLeviTruncatedInnerProduct` with
`x = λ + ρ_Q`, `x' = λ' + ρ_Q`. -/
def LeviRegularizedTruncatedInnerProductSquareIntegrableStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i),
    IsGenericCocharacter i ν →
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  ∀ (D : RelativeRootReflectionData i) (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (K : Subgroup (AdelicGroupPoints F G)),
    IsMaximalCompactSubgroup F G K →
  ∀ (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν,
      IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K),
    (∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      AdelicSiegelFactors.IsSiegelAlgebraicSetup F G T i ν T₀ j →
        AdelicSiegelFactors.IsPositiveTorusCompatible F G T i ν T₀ j K) →
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsClosedSubgroup rho →
  ∃ c₀ : ℝ,
  ∀ (S : ArthurTruncation.StandardIndex hG hi ν)
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν S.roots))), μM.IsHaarMeasure →
  ∀ (n : ℕ) (e : (Fin n → ℝ) ≃ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν S.roots))
    (β : (Fin n → ℝ) → ℝ), Continuous β → HasCompactSupport β →
  ∀ (φ ψ : AdelicGroupPoints F G → ℂ),
    IsSquareIntegrableInducedForm K (hK S).isCompact rho hsmooth hcalc
      (Standard.parabolicHom i ν S.roots) (Standard.unipotentToParabolic i ν S.roots)
      (Standard.leviToParabolic i ν S.roots) φ →
    IsSquareIntegrableInducedForm K (hK S).isCompact rho hsmooth hcalc
      (Standard.parabolicHom i ν S.roots) (Standard.unipotentToParabolic i ν S.roots)
      (Standard.leviToParabolic i ν S.roots) ψ →
  ∀ (lam lam' : ComplexCharacterParameter F (Standard.parabolicScheme i ν S.roots)) (Tp : V T),
    (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) →
    HasRegularizedLeviTruncatedInnerProduct hG hi D hK₀ hρ S.1 μM Tp e β
      (lam + halfModulusParameter F _) (lam' + halfModulusParameter F _)
      ((hK S).parameterTwist φ lam) ((hK S).parameterTwist ψ lam') 0
      (inducedInnerProduct K (hK S).isCompact (Standard.parabolicHom i ν S.roots)
        (Standard.leviToParabolic i ν S.roots) μM e β φ ψ)

end Langlands.Global
