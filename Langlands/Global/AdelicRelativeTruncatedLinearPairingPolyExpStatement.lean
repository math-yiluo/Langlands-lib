import Langlands.Global.AdelicRelativeTruncatedInnerProductPolyExpStatement

/-! # Polynomial exponential dependence of the linear truncated Levi pairing

The linear pairing underlying Lapid 2011, formula (11), printed p. 321, on the Levi `M_Q`
pairs the relatively truncated `φ` with `ψ` on the right-translated slice `m ↦ m g`.
`RelativeTruncatedLinearPairingPolyExpStatement` asserts integrability and polynomial
exponential dependence on the truncation parameter in a translated positive chamber.
The allowed exponents are those of `RelativeTruncatedInnerProductPolyExpStatement`.
The projection identity in `RelativeTruncationProjectionPairingStatement` identifies
this pairing with the pairing of the two truncated forms on a common regular chamber.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces

/-- Under the hypotheses of `RelativeTruncatedInnerProductPolyExpStatement`, there is a threshold
`c₀` uniform in the Levi, measure, forms, input bounds and translate `g`. For the fixed ambient
data, `b` bounds the lengths of the supplied constant-term expansions, `n` bounds their
polynomial orbit degrees, and the budget `l` depends only on `b` and `n`. For each such choice
of data and each `g`, a function `P` satisfying `IsPolyExpWithin A l P` gives the integral of
`m ↦ Λ^{t,Q} φ(m g) · conj(ψ(m g))` over `M_Q(F) \ M_Q(𝔸)¹` for every `t` with `α(t) > c₀`
for all simple relative roots of `G`. The integrand is integrable for the induced quotient
measure at each such `t`, and `A` is the same set of allowed exponents as in the
two-truncation statement. -/
def RelativeTruncatedLinearPairingPolyExpStatement : Prop :=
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
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  ∃ c₀ : ℝ, ∀ b n : ℕ, ∃ l : ℕ,
  ∀ (SQ : Finset (characterLattice T)), SQ ⊆ simpleFinset ν hG hi →
  ∀ (μM : Measure (normOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ)))), μM.IsHaarMeasure →
  let μMQ : Measure (NormOneRationalQuotient F (𝓕.M (𝓕.finsetIndex SQ))) :=
    LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ)))
      (isDiscrete_rationalNormOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ))) μM
  ∀ (φ ψ : AdelicGroupPoints F G → ℂ),
    𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ) φ →
    𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ) ψ →
  ∀ (k k' : StandardIndex F G i ν → ℕ),
    (∀ S, k S ≤ b) → (∀ S, k' S ≤ b) →
  ∀ (lam : ∀ S : StandardIndex F G i ν, Fin (k S) → ComplexCharacterParameter F (𝓕.P S))
    (lam' : ∀ S : StandardIndex F G i ν, Fin (k' S) → ComplexCharacterParameter F (𝓕.P S))
    (f : ∀ S : StandardIndex F G i ν, Fin (k S) → AdelicGroupPoints F G → ℂ)
    (f' : ∀ S : StandardIndex F G i ν, Fin (k' S) → AdelicGroupPoints F G → ℂ),
    (∀ S, S ≤ 𝓕.finsetIndex SQ → ∀ j, 𝓕.HasPolynomialOrbit S (lam S j) n (f S j)) →
    (∀ S, S ≤ 𝓕.finsetIndex SQ → ∀ j, 𝓕.HasPolynomialOrbit S (lam' S j) n (f' S j)) →
    (∀ S, S ≤ 𝓕.finsetIndex SQ → 𝓕.constantTerm S φ = ∑ j, f S j) →
    (∀ S, S ≤ 𝓕.finsetIndex SQ → 𝓕.constantTerm S ψ = ∑ j, f' S j) →
  let A : Set (V T →ₗ[ℝ] ℂ) :=
    {ℓ | ∃ (S : StandardIndex F G i ν) (_ : S ≤ 𝓕.finsetIndex SQ) (j : Fin (k S))
      (j' : Fin (k' S)),
      ℓ = relativeTruncatedInnerProductExponent F i ν hG hi hν D (SQ : Set (characterLattice T))
        S (lam S j) (lam' S j')}
  ∀ g : AdelicGroupPoints F G,
  ∃ P : V T → ℂ, Langlands.Analysis.IsPolyExpWithin A l P ∧
    ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) →
      Integrable (fun q : NormOneRationalQuotient F (𝓕.M (𝓕.finsetIndex SQ)) =>
        relativeTruncation hG hi D hK₀ hρ SQ Tp φ
            (map F (𝓕.M (𝓕.finsetIndex SQ)) G (𝓕.l (𝓕.finsetIndex SQ) ≫ 𝓕.p (𝓕.finsetIndex SQ))
              (q.out : normOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ))) * g) *
          (starRingEnd ℂ) (ψ
            (map F (𝓕.M (𝓕.finsetIndex SQ)) G (𝓕.l (𝓕.finsetIndex SQ) ≫ 𝓕.p (𝓕.finsetIndex SQ))
              (q.out : normOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ))) * g))) μMQ ∧
      ∫ q, relativeTruncation hG hi D hK₀ hρ SQ Tp φ
            (map F (𝓕.M (𝓕.finsetIndex SQ)) G (𝓕.l (𝓕.finsetIndex SQ) ≫ 𝓕.p (𝓕.finsetIndex SQ))
              (q.out : normOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ))) * g) *
          (starRingEnd ℂ) (ψ
            (map F (𝓕.M (𝓕.finsetIndex SQ)) G (𝓕.l (𝓕.finsetIndex SQ) ≫ 𝓕.p (𝓕.finsetIndex SQ))
              (q.out : normOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ))) * g)) ∂μMQ =
        P Tp

end Langlands.Global
