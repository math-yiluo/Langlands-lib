import Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement
import Langlands.Global.AdelicStandardParabolicFamilyConstruction
import Langlands.Global.AdelicExponentPolynomials
import Langlands.Global.AdelicHarishChandraDecomposition
import Langlands.Global.AdelicGroupNormOneFunctorial
import Langlands.Analysis.PolynomialExponentialLimitStatement

/-! # Levi inner products of relatively truncated automorphic forms are polynomial exponential

Lapid 2011, formula (11), printed p. 321, applies to the Levi subgroup `M_Q` of a standard
parabolic `Q` in the deduction of Lemma 5(2). The integral of the relatively truncated
forms over `M_Q(F) \ M_Q(𝔸)¹` is polynomial exponential on a translated positive chamber.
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

/-- The real-linear form `t ↦ ⟨x + ȳ − 2ρ_S, (t − t_Q)_S⟩` on `𝔞₀ = V T`. The parameters `x`,
`y` are unnormalized constant-term labels at `P_S`, and `Q` is the standard parabolic with
simple roots `J`. The projection `t_Q` is `ArthurRelative.levelProjection` at `J`, and
`(·)_S` is `toCharacterDual`. The bar is `parameterConj` and `ρ_S` is `halfModulusParameter`.
-/
def relativeTruncatedInnerProductExponent (F : Type) [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) [Mono i.hom.hom.left] (ν : cocharacterLattice T)
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (D : RelativeRootReflectionData i) (J : Set (characterLattice T)) (S : StandardIndex F G i ν)
    (x y : ComplexCharacterParameter F
      ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).P S)) :
    V T →ₗ[ℝ] ℂ :=
  letI := (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).affineP S
  letI := (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).finiteTypeP S
  (complexParameterPairing F ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).P S)
      (x + parameterConj F _ y -
        (2 : ℂ) • halfModulusParameter F
          ((StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).P S))).comp
    ((toCharacterDual F i ν S.1).comp
      (LinearMap.id - ArthurRelative.levelProjection hG hi ν D J))

/-- Lapid 2011, formula (11), for the Levi subgroups of all standard parabolics `Q`. For
automorphic forms on `Q(F) U_Q(𝔸) \ G(𝔸)` the integral of
`Λ^{t,Q} φ(m g) · conj(Λ^{t,Q} ψ(m g))` over `M_Q(F) \ M_Q(𝔸)¹` agrees with a polynomial
exponential on the chamber `α(t) > c₀` for all simple roots of `G`. The exponent set consists
of the forms `relativeTruncatedInnerProductExponent` for pairs of the supplied constant-term
labels at each `P_S ⊆ Q`. The threshold `c₀` is uniform in the Levi, measure, forms, bounds
and `g`. With the ambient data fixed, the budget `l` depends only on the input bounds `b, n`.
-/
def RelativeTruncatedInnerProductPolyExpStatement : Prop :=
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
      ∫ q, relativeTruncation hG hi D hK₀ hρ SQ Tp φ
            (map F (𝓕.M (𝓕.finsetIndex SQ)) G (𝓕.l (𝓕.finsetIndex SQ) ≫ 𝓕.p (𝓕.finsetIndex SQ))
              (q.out : normOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ))) * g) *
          (starRingEnd ℂ) (relativeTruncation hG hi D hK₀ hρ SQ Tp ψ
            (map F (𝓕.M (𝓕.finsetIndex SQ)) G (𝓕.l (𝓕.finsetIndex SQ) ≫ 𝓕.p (𝓕.finsetIndex SQ))
              (q.out : normOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ))) * g)) ∂μMQ =
        P Tp

end Langlands.Global
