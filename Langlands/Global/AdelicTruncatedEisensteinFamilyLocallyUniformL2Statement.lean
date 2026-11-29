import Langlands.Global.AdelicTruncatedEisensteinUniformAsymptoticsStatement

/-! # Truncated Eisenstein families: `L²` bounds locally uniform in the truncation parameter

For every maximal compact subgroup `K` of `G(𝔸)` with the four conditions of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`, this module states the square
integrability of the truncations `Λ^T E(i e(x))` of a holomorphic family of Eisenstein series on
`G(F) \ G(𝔸)¹`, with an `L²` bound uniform for `x` in a compact set and `T` in a compact set of
sufficiently regular truncation parameters (given in real linear coordinates).

* `LocalTruncatedEisensteinFamilyLocallyUniformL2Statement`: the proposition. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct CompactlySupported Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces

/-- **Arthur 1980, Lemma 1.4, for holomorphic families of Eisenstein series: `L²` bounds of
truncations, locally uniform in the truncation parameter.**

For every subgroup `K` of `G(𝔸)` with the four conditions of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`, all `D`, `hρ`, `hK₀`, `hK` and all
data of the third conjunct of that proposition (a holomorphic family `E = ∑_l b_l E_P(v_l)` with
domain of holomorphy `DE` and a compact set `C` of coordinates `x` with `i e(x) ∈ DE`), there is
a threshold `c₀` such that for every real linear map `φ : ℝ^k → V T` and every compact set
`U ⊆ ℝ^k` with `c₀ < β(φ y)` for all `y ∈ U` and all simple relative roots `β` there is one
bound `B` with: for all `y ∈ U` and `x ∈ C`, the truncation `Λ^{φ y} E(i e(x))` on
`G(F) \ G(𝔸)¹` is square integrable and `∫ |Λ^{φ y} E(i e(x))|² ≤ B`. Compact sets of
truncation parameters are described through `φ` because `V T` carries no topology here. The
sources work with one suitable maximal compact subgroup (Arthur 2005, §4); the proposition is
asserted for every `K` with the four conditions. -/
def LocalTruncatedEisensteinFamilyLocallyUniformL2Statement : Prop :=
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
  ∃ c₀ : ℝ, ∀ (k : ℕ) (φ : (Fin k → ℝ) →ₗ[ℝ] V T) (U : Set (Fin k → ℝ)), IsCompact U →
    (∀ y ∈ U, ∀ β ∈ simpleRelativeRoots i ν, c₀ < eval T β (φ y)) →
    ∃ B : ℝ, ∀ y ∈ U, ∀ x ∈ C,
      MemLp (ΛE (φ y) x) 2 μQ ∧ ∫ q, ‖ΛE (φ y) x q‖ ^ 2 ∂μQ ≤ B

end Langlands.Global
