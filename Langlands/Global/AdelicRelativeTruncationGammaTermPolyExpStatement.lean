import Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement
import Langlands.Global.AdelicStandardParabolicFamilyConstruction
import Langlands.Global.AdelicExponentPolynomials
import Langlands.Global.AdelicHarishChandraDecomposition
import Langlands.Global.AdelicGroupNormOneFunctorial
import Langlands.Analysis.PolynomialExponentialLimitStatement
import Langlands.GroupScheme.Rational.ArthurRelativeGammaPrime

/-! # The terms of Arthur's `Γ'` expansion of a truncated Levi pairing are polynomial exponential

Let `R ⊆ Q` be standard parabolic subgroups, `φ`, `ψ ∈ 𝒜_Q` automorphic forms on
`Q(F) U_Q(𝔸) \ G(𝔸)`, `g ∈ G(𝔸)` and `T_1 ∈ 𝔞_0` regular enough. Substituting Arthur's
inversion formula for `Γ'` (Arthur 1981, §2, p.13) into the relative truncation
`relativeTruncation`, as Arthur substitutes it into the truncated kernel on p.16, writes
`Λ^{T_1 + X, Q} φ` as the sum over `R ⊆ Q` of
`x ↦ ∑_{δ ∈ R(F) \ Q(F)} Λ^{T_1, R} φ(δx) Γ'^Q_R(H_0(δx) − T_1, X)`.
This uses Arthur's sign `(−1)^{dim 𝔞_{Q'}^Q}` on the summand of `Q' ⊆ Q` in `Λ^{T,Q}` (Arthur
2005, §13, p.73), the sign of `relativeTruncation`. Lapid 2011, p.312, prints
`(−1)^{dim 𝔞_{Q'}^G}` instead.
This module states that the Levi pairing of one such term with `ψ`,
`X ↦ ∫_{M_Q(F) \ M_Q(𝔸)¹} ∑_{δ ∈ R(F) \ Q(F)} Λ^{T_1, R} φ(δ m g) Γ'^Q_R(H_0(δ m g) − T_1, X)
  · conj(ψ(m g)) dm`,
is a polynomial exponential function of `X ∈ 𝔞_0`, with exponents
`X ↦ ⟨λ + μ̄ − 2ρ_R, ((X^Q)_{R'})_R⟩` for the exponents `λ`, `μ` of `φ_R`, `ψ_R` and the standard
parabolic subgroups `R ⊆ R' ⊆ Q`, and with a budget for the exponents counted with multiplicity
that depends only on the group and on bounds for the number of exponents of `φ_R`, `ψ_R` and
their degrees.
This is the computation in Arthur 1981, Lemma 2.2 (pp.15–16) and the proof of Proposition 2.3
(pp.16–18), carried out for the Levi subgroup `M_Q` as Lapid 2011, formula (11) (p.321) needs it.

* `relativeGammaTermExponent`: the exponent `X ↦ ⟨x + ȳ − 2ρ_R, ((X − X_Q)_{R'})_R⟩`.
* `RelativeTruncationGammaTermPolyExpStatement`: the proposition. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces

/-- The exponent in `X` contributed by two unnormalized exponents `x`, `y` of constant terms
along the standard parabolic `R = P_S` of the canonical family, the standard parabolic `Q` with
`Δ_0^Q = J` and an intermediate standard parabolic `R'` with `Δ_0^{R'} = J'`: the real-linear
form `X ↦ ⟨x + ȳ − 2ρ_R, ((X − X_Q)_{R'})_R⟩` on `𝔞_0 = V T`. Here `X_Q` and `(·)_{R'}` are the
projections to `𝔞_Q` and `𝔞_{R'}` along `𝔞_0^Q` and `𝔞_0^{R'}` (`ArthurRelative.levelProjection`),
so that `(X − X_Q)_{R'} = (X^Q)_{R'} ∈ 𝔞_{R'}^Q`; `(·)_R` is the map `𝔞_0 → 𝔞_R`
(`toCharacterDual`), `ȳ` is the conjugate parameter (`parameterConj`) and
`ρ_R = halfModulusParameter`. -/
def relativeGammaTermExponent (F : Type) [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) [Mono i.hom.hom.left] (ν : cocharacterLattice T)
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (D : RelativeRootReflectionData i) (J J' : Set (characterLattice T))
    (S : StandardIndex F G i ν)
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
      ((ArthurRelative.levelProjection hG hi ν D J').comp
        (LinearMap.id - ArthurRelative.levelProjection hG hi ν D J)))

/-- **The terms of Arthur's `Γ'` expansion of a truncated Levi pairing are polynomial
exponential** (Arthur 1981, §2, Lemma 2.2 and the proof of Proposition 2.3, pp.15–18, for the
Levi subgroup `M_Q`, as used for Lapid 2011, (11), p.321).

The data and hypotheses on `F`, `G`, `K`, `rho` are those of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`. There is a threshold `c₀` such that
for all bounds `b` (number of exponents) and `n` (degrees) there is `l` with the following
property. Let `Q` and `R ⊆ Q` be standard parabolic subgroups (`Δ_0^Q = SQ`, `Δ_0^R = SR`),
`μ_M` a Haar measure on `M_Q(𝔸)¹`, `φ`, `ψ ∈ 𝒜_Q` automorphic forms on `Q(F) U_Q(𝔸) \ G(𝔸)`
whose constant terms along `R` are sums `φ_R = ∑_{j < k} f_j`, `ψ_R = ∑_{j < k'} f'_j`
(`k, k' ≤ b`) of functions with generalized unnormalized exponents `λ_j`, `λ'_j` and polynomial
degrees at most `n`, `g ∈ G(𝔸)` and `T_1 ∈ 𝔞_0` with `c₀ < α(T_1)` for all simple relative roots
`α`. Then there is `P ∈ PE_{≤ l}(A)` on `𝔞_0`, with `A` the set of the forms
`relativeGammaTermExponent SQ SR' R λ_j λ'_{j'}` (`SR ⊆ SR' ⊆ SQ`), such that for every
`X ∈ 𝔞_0` the function
`m ↦ (∑_{δ ∈ R(F) \ Q(F)} Λ^{T_1, R} φ(δ m g) Γ'^Q_R(H_0(δ m g) − T_1, X)) · conj(ψ(m g))`
is integrable on `M_Q(F) \ M_Q(𝔸)¹` and its integral is `P(X)`. -/
def RelativeTruncationGammaTermPolyExpStatement : Prop :=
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
  ∀ (SR : Finset (characterLattice T)), SR ⊆ SQ →
  ∀ (μM : Measure (normOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ)))), μM.IsHaarMeasure →
  let μMQ : Measure (NormOneRationalQuotient F (𝓕.M (𝓕.finsetIndex SQ))) :=
    LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ)))
      (isDiscrete_rationalNormOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ))) μM
  ∀ (φ ψ : AdelicGroupPoints F G → ℂ),
    𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ) φ →
    𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ) ψ →
  ∀ (k k' : ℕ), k ≤ b → k' ≤ b →
  ∀ (lam : Fin k → ComplexCharacterParameter F (𝓕.P (𝓕.finsetIndex SR)))
    (lam' : Fin k' → ComplexCharacterParameter F (𝓕.P (𝓕.finsetIndex SR)))
    (f : Fin k → AdelicGroupPoints F G → ℂ) (f' : Fin k' → AdelicGroupPoints F G → ℂ),
    (∀ j, 𝓕.HasPolynomialOrbit (𝓕.finsetIndex SR) (lam j) n (f j)) →
    (∀ j, 𝓕.HasPolynomialOrbit (𝓕.finsetIndex SR) (lam' j) n (f' j)) →
    𝓕.constantTerm (𝓕.finsetIndex SR) φ = ∑ j, f j →
    𝓕.constantTerm (𝓕.finsetIndex SR) ψ = ∑ j, f' j →
  let A : Set (V T →ₗ[ℝ] ℂ) :=
    {ℓ | ∃ (SR' : Finset (characterLattice T)) (_ : SR ⊆ SR') (_ : SR' ⊆ SQ) (j : Fin k)
      (j' : Fin k'),
      ℓ = relativeGammaTermExponent F i ν hG hi hν D (SQ : Set (characterLattice T))
        (SR' : Set (characterLattice T)) (𝓕.finsetIndex SR) (lam j) (lam' j')}
  ∀ (g : AdelicGroupPoints F G) (T₁ : V T), (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α T₁) →
  ∃ P : V T → ℂ, Langlands.Analysis.IsPolyExpWithin A l P ∧
    ∀ X : V T,
      Integrable (fun q : NormOneRationalQuotient F (𝓕.M (𝓕.finsetIndex SQ)) =>
        (∑' c : RelativeCosets (F := F) (i := i) (ν := ν) (SR : Set (characterLattice T))
            (SQ : Set (characterLattice T)),
          relativeTruncation hG hi D hK₀ hρ SR T₁ φ
              ((((Quotient.out c : parabolicRationalSubgroup F
                (Standard.parabolicHom i ν (SQ : Set (characterLattice T)))) :
                  rationalSubgroup F G) : AdelicGroupPoints F G) *
                (map F (𝓕.M (𝓕.finsetIndex SQ)) G (𝓕.l (𝓕.finsetIndex SQ) ≫ 𝓕.p (𝓕.finsetIndex SQ))
                  (q.out : normOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ))) * g)) *
            (ArthurRelative.gammaPrime hG hi ν D SR SQ
              (height hi hK₀ hρ
                ((((Quotient.out c : parabolicRationalSubgroup F
                  (Standard.parabolicHom i ν (SQ : Set (characterLattice T)))) :
                    rationalSubgroup F G) : AdelicGroupPoints F G) *
                  (map F (𝓕.M (𝓕.finsetIndex SQ)) G
                    (𝓕.l (𝓕.finsetIndex SQ) ≫ 𝓕.p (𝓕.finsetIndex SQ))
                    (q.out : normOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ))) * g)) - T₁) X : ℂ)) *
          (starRingEnd ℂ) (ψ
            (map F (𝓕.M (𝓕.finsetIndex SQ)) G (𝓕.l (𝓕.finsetIndex SQ) ≫ 𝓕.p (𝓕.finsetIndex SQ))
              (q.out : normOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ))) * g))) μMQ ∧
      ∫ q, (∑' c : RelativeCosets (F := F) (i := i) (ν := ν) (SR : Set (characterLattice T))
            (SQ : Set (characterLattice T)),
          relativeTruncation hG hi D hK₀ hρ SR T₁ φ
              ((((Quotient.out c : parabolicRationalSubgroup F
                (Standard.parabolicHom i ν (SQ : Set (characterLattice T)))) :
                  rationalSubgroup F G) : AdelicGroupPoints F G) *
                (map F (𝓕.M (𝓕.finsetIndex SQ)) G (𝓕.l (𝓕.finsetIndex SQ) ≫ 𝓕.p (𝓕.finsetIndex SQ))
                  (q.out : normOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ))) * g)) *
            (ArthurRelative.gammaPrime hG hi ν D SR SQ
              (height hi hK₀ hρ
                ((((Quotient.out c : parabolicRationalSubgroup F
                  (Standard.parabolicHom i ν (SQ : Set (characterLattice T)))) :
                    rationalSubgroup F G) : AdelicGroupPoints F G) *
                  (map F (𝓕.M (𝓕.finsetIndex SQ)) G
                    (𝓕.l (𝓕.finsetIndex SQ) ≫ 𝓕.p (𝓕.finsetIndex SQ))
                    (q.out : normOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ))) * g)) - T₁) X : ℂ)) *
          (starRingEnd ℂ) (ψ
            (map F (𝓕.M (𝓕.finsetIndex SQ)) G (𝓕.l (𝓕.finsetIndex SQ) ≫ 𝓕.p (𝓕.finsetIndex SQ))
              (q.out : normOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ))) * g)) ∂μMQ =
        P X

end Langlands.Global
