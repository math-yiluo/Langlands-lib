import Langlands.Global.AdelicTruncatedEisensteinUniformAsymptoticsStatement

/-! # Truncated Eisenstein families: continuity of the truncations in `L²`

For every maximal compact subgroup `K` of `G(𝔸)` with the four conditions of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`, this module states that the
truncation `Λ^T E(i e(x))` of a holomorphic family of Eisenstein series on `G(F) \ G(𝔸)¹`
depends continuously on the coordinates `x` of the parameter as an element of `L²`, for `x` in a
compact set `C` with `i e(x)` in the domain of holomorphy and every sufficiently regular `T`.

* `LocalTruncatedEisensteinFamilyL2ContinuityStatement`: the proposition. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct Filter Topology
open scoped CategoryTheory.MonObj TensorProduct CompactlySupported Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces

/-- **Continuity in `L²` of truncated holomorphic families of Eisenstein series (Arthur 1980,
Lemma 1.4).**

For every subgroup `K` of `G(𝔸)` with the four conditions of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`, all `D`, `hρ`, `hK₀`, `hK` and all
data of `LocalTruncatedEisensteinFamilyLocallyUniformL2Statement` (a holomorphic family
`E = ∑_l b_l E_P(v_l)` with domain of holomorphy `DE` and a compact set `C` of coordinates `x`
with `i e(x) ∈ DE`), there is a threshold `c₀` such that for every `T` with `c₀ < β(T)` for all
simple relative roots `β` and every `x ∈ C`, the truncation `Λ^T E(i e(x))` on
`G(F) \ G(𝔸)¹` is square integrable, and the `L²` norm of `Λ^T E(i e(y)) - Λ^T E(i e(x))`
tends to `0` as `y` tends to `x` within `C`. -/
def LocalTruncatedEisensteinFamilyL2ContinuityStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i),
    IsGenericCocharacter i ν →
  ∀ K : Subgroup (AdelicGroupPoints F G),
    IsMaximalCompactSubgroup F G K →
    (∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      AdelicSiegelFactors.IsSiegelAlgebraicSetup F G T i ν T₀ j →
        AdelicSiegelFactors.IsPositiveTorusCompatible F G T i ν T₀ j K) →
  ∀ (D : RelativeRootReflectionData i) (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hK : ∀ S : StandardIndex hG hi ν, IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K),
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsClosedSubgroup rho →
  ∀ (μ₁ : Measure (normOneSubgroup F G)), μ₁.IsHaarMeasure →
  ∀ (J : StandardIndex hG hi ν) (q : ℕ) (v : Fin q → AdelicGroupPoints F G → ℂ)
    (b : Fin q → ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → ℂ)
    (E : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) →
      AdelicGroupPoints F G → ℂ)
    (DE : Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots))),
    (∀ l, IsSquareIntegrableInducedForm K (hK J).isCompact rho hsmooth hcalc
      (Standard.parabolicHom i ν J.roots) (Standard.unipotentToParabolic i ν J.roots)
      (Standard.leviToParabolic i ν J.roots) (v l)) →
    (∀ l, IsMeromorphicInCoordinatesOn (b l) Set.univ) →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE) →
    (∃ R : ℝ, ∀ lam, IsStandardRegularParameter D J.roots R lam → ∀ g,
      E lam g = ∑ l, b l lam * (hK J).eisensteinSeries (v l) lam g) →
  ∀ (n : ℕ)
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J.roots))
    (C : Set (Fin n → ℝ)), IsCompact C →
    (∀ x ∈ C, imaginaryParameter F _ (e x) ∈ DE) →
  let μQ : Measure (NormOneRationalQuotient F G) :=
    LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F G)
      (isDiscrete_rationalNormOneSubgroup F G) μ₁
  let ΛE (Tp : V T) (x : Fin n → ℝ) (q : NormOneRationalQuotient F G) : ℂ :=
    normOneTruncation hG hi D hK₀ hρ Tp (fun g => E (imaginaryParameter F _ (e x)) g) q.out
  ∃ c₀ : ℝ, ∀ Tp : V T, (∀ β ∈ simpleRelativeRoots i ν, c₀ < eval T β Tp) →
    ∀ x ∈ C, MemLp (ΛE Tp x) 2 μQ ∧
      Tendsto (fun y => eLpNorm (fun q => ΛE Tp y q - ΛE Tp x q) 2 μQ) (𝓝[C] x) (𝓝 0)

end Langlands.Global
