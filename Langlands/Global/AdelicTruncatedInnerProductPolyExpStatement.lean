import Langlands.Global.AdelicRelativeTruncatedInnerProductPolyExpStatement

/-! # Inner products of truncated automorphic forms on the norm-one quotient

Lapid 2011, formula (11), printed p. 321, states that the inner product of `Λ^t φ` and `Λ^t ψ`
on `G(F) \ G(𝔸)¹` is polynomial exponential in `t` on a translated positive chamber.
Lapid cites Lapid–Rogawski 2003, Proposition 8.4.1.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces

/-- The real-linear form `t ↦ ⟨x + ȳ − 2ρ_S, (t − t_G)_S⟩` on `𝔞₀ = V T`, for unnormalized
constant-term labels `x` and `y` at `P_S`. It is the relative exponent at `Q = G`, indexed by
`simpleRelativeRoots i ν`. The component `t^G = t − t_G` lies in the coroot span, and `(·)_S`
is `toCharacterDual`. The bar is `parameterConj` and `ρ_S` is `halfModulusParameter`.
-/
def truncatedInnerProductExponent (F : Type) [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) [Mono i.hom.hom.left] (ν : cocharacterLattice T)
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (D : RelativeRootReflectionData i) (S : StandardIndex F G i ν)
    (x y : ComplexCharacterParameter F
      ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).P S)) :
    V T →ₗ[ℝ] ℂ :=
  relativeTruncatedInnerProductExponent F i ν hG hi hν D (simpleRelativeRoots i ν) S x y

/-- Lapid 2011, formula (11), on `G`. Fix the group data and a Haar measure `μ₁` on `G(𝔸)¹`.
There is a threshold `c₀`, and for each bound `b` on the number of constant-term summands
and `n` on their orbit degrees there is a budget `l`. For all automorphic forms `φ`, `ψ` on
`G(F) \ G(𝔸)` with such expansions at every standard parabolic, the `normOneTruncation`
inner product on `G(F) \ G(𝔸)¹` agrees with a function in `IsPolyExpWithin A l` whenever
`α(t) > c₀` for every simple relative root `α`. The set `A` consists of the forms
`truncatedInnerProductExponent` for pairs of supplied labels at the same parabolic.
-/
def TruncatedInnerProductPolyExpStatement : Prop :=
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
  ∀ (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K),
    (∀ S : ArthurTruncation.StandardIndex hG hi ν,
      IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K) →
    (∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      AdelicSiegelFactors.IsSiegelAlgebraicSetup F G T i ν T₀ j →
        AdelicSiegelFactors.IsPositiveTorusCompatible F G T i ν T₀ j K) →
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom),
    IsClosedSubgroup rho →
  ∀ (μ₁ : Measure (normOneSubgroup F G)), μ₁.IsHaarMeasure →
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  let μQ : Measure (NormOneRationalQuotient F G) :=
    LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F G)
      (isDiscrete_rationalNormOneSubgroup F G) μ₁
  ∃ c₀ : ℝ, ∀ b n : ℕ, ∃ l : ℕ,
  ∀ (φ ψ : AdelicGroupPoints F G → ℂ),
    𝓕.IsAutomorphicOn hsmooth Kinf rho 𝓕.top φ →
    𝓕.IsAutomorphicOn hsmooth Kinf rho 𝓕.top ψ →
  ∀ (k k' : StandardIndex F G i ν → ℕ),
    (∀ S, k S ≤ b) → (∀ S, k' S ≤ b) →
  ∀ (lam : ∀ S : StandardIndex F G i ν, Fin (k S) → ComplexCharacterParameter F (𝓕.P S))
    (lam' : ∀ S : StandardIndex F G i ν, Fin (k' S) → ComplexCharacterParameter F (𝓕.P S))
    (f : ∀ S : StandardIndex F G i ν, Fin (k S) → AdelicGroupPoints F G → ℂ)
    (f' : ∀ S : StandardIndex F G i ν, Fin (k' S) → AdelicGroupPoints F G → ℂ),
    (∀ S j, 𝓕.HasPolynomialOrbit S (lam S j) n (f S j)) →
    (∀ S j, 𝓕.HasPolynomialOrbit S (lam' S j) n (f' S j)) →
    (∀ S, 𝓕.constantTerm S φ = ∑ j, f S j) →
    (∀ S, 𝓕.constantTerm S ψ = ∑ j, f' S j) →
  let A : Set (V T →ₗ[ℝ] ℂ) :=
    {ℓ | ∃ (S : StandardIndex F G i ν) (j : Fin (k S)) (j' : Fin (k' S)),
      ℓ = truncatedInnerProductExponent F i ν hG hi hν D S (lam S j) (lam' S j')}
  ∃ P : V T → ℂ, Langlands.Analysis.IsPolyExpWithin A l P ∧
    ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) →
      ∫ q, normOneTruncation hG hi D hK₀ hρ Tp (fun x => φ x) q.out *
          (starRingEnd ℂ) (normOneTruncation hG hi D hK₀ hρ Tp (fun x => ψ x) q.out) ∂μQ =
        P Tp

end Langlands.Global
