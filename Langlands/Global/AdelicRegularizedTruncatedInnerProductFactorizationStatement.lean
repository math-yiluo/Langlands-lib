import Langlands.Global.AdelicRegularizedTruncatedInnerProduct
import Langlands.Global.AdelicLeviRegularizedTruncatedInnerProduct
import Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement
import Langlands.Global.AdelicStandardParabolicFamilyConstruction
import Langlands.Global.AdelicHarishChandraDecomposition

/-! # Factorization of the regularized integral `I_Q` through the Levi integral `I^{M_Q}`

Lapid 2011, §7 (p.324): for automorphic forms `φ`, `ψ ∈ 𝒜_Q` on which the split component
`A_Q` of `M_Q(𝔸)` acts by the characters `a ↦ a^x`, `a ↦ a^{x'}`, the regularized integral
`I_Q(φ, ψ, τ̂_Q, T, ω)` (`regularizedTruncatedInnerProduct`) factors as

`I_Q(φ, ψ, τ̂_Q, T, ω) = (−1)^{dim 𝔞_Q^G} vol(𝔞_Q^G / L_Q) e^{⟨Λ + ω, T_Q⟩}
  ∏_{α ∈ Δ_Q} ⟨Λ + ω, α^∨⟩⁻¹ ∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk`,

with `Λ = x + x̄' − 2ρ_Q` (Lapid's `wλ + w'\overline{λ'}` in unitary normalization). Lapid writes
the terms `(−1)^{dim 𝔞_Q^G} I_Q(·, ·, τ̂_Q, T, ω)` of `J_1(T, ω)` in this form, without the sign:
each of the `dim 𝔞_Q^G` half-line integrals is `∫_0^∞ e^{t⟨Λ + ω, α^∨⟩} dt = −⟨Λ + ω, α^∨⟩⁻¹`.
Lapid's `T` lies in `𝔞_0^G`; here `T ∈ 𝔞_0`, and `T_Q` becomes the projection to `𝔞_Q` of
`T^G = T − T_G`. The proposition `RegularizedTruncatedInnerProductFactorizationStatement` states
the factorization for the values of the meromorphic continuations at a point `ω₀` off the
hyperplanes `⟨Λ + ω, α^∨⟩ = 0`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces

/-- **Lapid 2011, §7 (p.324): factorization of `I_Q(φ, ψ, τ̂_Q, T, ω)` through the Levi integral
`∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk`.**

Setting and normalizations as in `LocalTruncatedEisensteinInnerProductStatement`, for every
subgroup `K` of `G(𝔸)` with its four conditions: a basis `c` of `𝔞_G ⊆ 𝔞_0`, a Haar measure `μ₁`
on `G(𝔸)¹` with `dg = dμ₁ · d𝔞_G` (expressed through a section `s` of `H_G`), and, for the
standard parabolic subgroup `Q` (indexed by `S`, `Δ_0^Q = S.roots`), a Haar measure `μ_M` on
`M_Q(𝔸)` compatible with Mathlib's Haar measure on `G(𝔸)` for the Iwasawa decomposition, a
linear isomorphism `e : ℝⁿ ≃ X^*(Q) ⊗ ℝ` (Lebesgue measure on `𝔞_Q` in the dual coordinates) and
a continuous compactly supported weight `β` of integral `1`.

Let `φ`, `ψ ∈ 𝒜_Q` (automorphic forms on `Q(F) U_Q(𝔸) \ G(𝔸)` for `rho` and `K_∞ = K ∩ G(F_∞)`)
satisfy `φ(a g) = a^x φ(g)` and `ψ(a g) = a^{x'} ψ(g)` for `a` in the split component `A_Q`
(`RestrictionSplitCentre.canonicalSubgroup`) of `M_Q(𝔸)`, `x`, `x' ∈ X^*(Q) ⊗ ℂ`. For
`T ∈ 𝔞_0` and `ω₀ ∈ 𝔞_{0,ℂ}^*` put `Λ = x + x̄' − 2ρ_Q` (`x̄' = parameterConj x'`,
`ρ_Q = halfModulusParameter`) and, for `H ∈ 𝔞_0`,
`ex(H) = ⟨Λ, H_Q⟩ + ω₀(H_Q)`, where `⟨Λ, H_Q⟩` pairs `Λ` with the image of `H` in
`𝔞_Q = Hom(X^*(Q), ℝ)` (`toCharacterDual`) and `H_Q = ArthurRelative.levelProjection` is the
projection of `𝔞_0` onto `𝔞_Q`. Suppose `ex(α^∨) ≠ 0` for every `α ∈ Δ_0 ∖ Δ_0^Q`
(`α^∨ = corootVector D α`). If `v` is a value at `ω₀` of the meromorphic continuation of the
Levi integral (`HasRegularizedLeviTruncatedInnerProduct` with the exponents `x`, `x'`), then
`(−1)^{|Δ_0 ∖ Δ_0^Q|} vol(𝔞_Q^G / L_Q) e^{ex(T^G)} ∏_{α ∈ Δ_0 ∖ Δ_0^Q} ex(α^∨)⁻¹ · v` is a value
at `ω₀` of the meromorphic continuation of `I_Q(φ, ψ, τ̂_Q, T, ω)`
(`HasRegularizedTruncatedInnerProduct` with `Δ_0^P = Δ_0^Q`), where `vol(𝔞_Q^G / L_Q)` is
`corootCovolume` and `T^G = T − T_G` with `T_G` the projection of `T` onto `𝔞_G`
(`ex(T^G) = ⟨Λ + ω₀, (T^G)_Q⟩`). -/
def RegularizedTruncatedInnerProductFactorizationStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν),
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let 𝓕 := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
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
    (hsmooth : SmoothOfRelativeDimension d G.X.hom),
    IsClosedSubgroup rho →
  ∀ (m : ℕ) (c : Fin m → V T), LinearIndependent ℝ c →
    Submodule.span ℝ (Set.range c) = relativeCentralDirections i →
  ∀ (μ₁ : Measure (normOneSubgroup F G)), μ₁.IsHaarMeasure →
  ∀ (s : (Fin m → ℝ) → AdelicGroupPoints F G),
    (∀ (y : Fin m → ℝ) (χ : rationalCharacters G),
      characterLog F G (s y) χ =
        pair T (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] χ)) (∑ k, y k • c k)) →
    (∀ f : CompactlySupportedContinuousMap (AdelicGroupPoints F G) ℂ,
      ∫ g, f g ∂(Measure.haar : Measure (AdelicGroupPoints F G)) =
        ∫ y, ∫ x, f ((x : AdelicGroupPoints F G) * s y) ∂μ₁ ∂(volume : Measure (Fin m → ℝ))) →
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  ∀ (S : ArthurTruncation.StandardIndex hG hi ν)
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν S.roots))),
    μM.IsHaarMeasure →
    IsIwasawaCompatibleMeasure K (hK S).isCompact (Standard.parabolicHom i ν S.roots)
      (Standard.unipotentToParabolic i ν S.roots) (Standard.leviToParabolic i ν S.roots) μM →
  ∀ (n : ℕ) (e : (Fin n → ℝ) ≃ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν S.roots))
    (β : (Fin n → ℝ) → ℝ), Continuous β → HasCompactSupport β → ∫ y, β y = 1 →
  ∀ (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν S.roots))
    (φ ψ : AdelicGroupPoints F G → ℂ),
    𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex S.1) φ →
    𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex S.1) ψ →
    (∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F (Standard.leviScheme i ν S.roots),
      ∀ g : AdelicGroupPoints F G,
        φ (map F _ G (Standard.parabolicHom i ν S.roots)
            (map F _ _ (Standard.leviToParabolic i ν S.roots) a) * g) =
          parameterPower F _ x (map F _ _ (Standard.leviToParabolic i ν S.roots) a) * φ g) →
    (∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F (Standard.leviScheme i ν S.roots),
      ∀ g : AdelicGroupPoints F G,
        ψ (map F _ G (Standard.parabolicHom i ν S.roots)
            (map F _ _ (Standard.leviToParabolic i ν S.roots) a) * g) =
          parameterPower F _ x' (map F _ _ (Standard.leviToParabolic i ν S.roots) a) * ψ g) →
  ∀ (Tp : V T) (ω₀ : V T →ₗ[ℝ] ℂ),
  let Λ : ComplexCharacterParameter F (Standard.parabolicScheme i ν S.roots) :=
    x + parameterConj F _ x' - (2 : ℂ) • halfModulusParameter F _
  let ex (H : V T) : ℂ :=
    complexParameterPairing F _ Λ (toCharacterDual F i ν S.roots H) +
      ω₀ (ArthurRelative.levelProjection hG hi ν D S.roots H)
  (∀ α ∈ simpleFinset ν hG hi \ S.1, ex (corootVector D α) ≠ 0) →
  ∀ v : ℂ,
    HasRegularizedLeviTruncatedInnerProduct hG hi D hK₀ hρ S.1 μM Tp e β x x' φ ψ ω₀ v →
    HasRegularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ S.1 Tp φ ψ ω₀
      ((-1 : ℂ) ^ (simpleFinset ν hG hi \ S.1).card *
          (corootCovolume hG hi ν D S e c : ℂ) *
          Complex.exp (ex (Tp - ArthurRelative.levelProjection hG hi ν D
            (simpleRelativeRoots i ν) Tp)) /
          (∏ α ∈ simpleFinset ν hG hi \ S.1, ex (corootVector D α)) * v)

end Langlands.Global
