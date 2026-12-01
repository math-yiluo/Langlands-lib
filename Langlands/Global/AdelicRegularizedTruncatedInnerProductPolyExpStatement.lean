import Langlands.Global.AdelicRegularizedTruncatedInnerProduct
import Langlands.Global.AdelicTruncatedInnerProductPolyExpStatement

/-! # Regularized inner products of truncated forms are polynomial exponential in `T`

Lapid 2011, Lemma 5 (2) (p.321): for automorphic forms `φ`, `ψ ∈ 𝒜_P` and `ω` outside finitely
many singular hyperplanes,
`T ↦ I_P(φ, ψ, τ̂_P, T, ω) ∈ PE(⋃_{R ⊆ Q ⊆ P} (ω_Q + E_R(φ) + conj E_R(ψ)))` on `𝔞_0^G`.
The proposition `RegularizedTruncatedInnerProductPolyExpStatement` states it with the cone
`χ_C = τ̂_P`, on a translate of the positive chamber, with a degree budget controlled by the
bounds `b`, `n` alone and a set of singular hyperplanes given by a function of `P` and the
exponents alone. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces

/-- **Lapid 2011, Lemma 5 (2) (p.321): Lapid's regularized integrals are polynomial exponential
in the truncation parameter.**

For every number field `F`, connected reductive `G`, maximal split torus `i`, generic cocharacter
`ν` (with the canonical standard parabolic family `𝓕`), reflection data `D`, comparison `hρ`,
subgroup `K` of `G(𝔸)` with the four conditions of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`, closed matrix embedding `rho`,
smooth structure `hsmooth` and Haar measure `μ₁` on `G(𝔸)¹`, there are a threshold `c₀` and a
function `H` with the following property. `H` assigns to every `SP` and all families of
unnormalized exponents `λ_{S,j}` (`j < k_S`) and `λ'_{S,j}` (`j < k'_S`) along the standard
parabolics `P_S` a finite set `H(SP, k, k', λ, λ')` of affine hyperplanes `{ω | ω(X) = z}`
(`X ≠ 0`) in `𝔞_{0,ℂ}^*`; so these hyperplanes depend only on `SP` and the exponents, not on the
bounds `b`, `n` below. For all bounds `b` (number of exponents) and `n` (degrees) there is `l`
such that for every standard parabolic `P` (with `Δ_0^P = SP`) and all such exponent families
with `k_S, k'_S ≤ b` the following holds. Let `φ`, `ψ ∈ 𝒜_P` (on `P(F) U_P(𝔸) \ G(𝔸)`, for
`rho` and `K_∞ = K ∩ G(F_∞)`) have constant terms along every standard parabolic `P_S ⊆ P` that
are sums `φ_{P_S} = ∑_{j < k_S} f_{S,j}`, `ψ_{P_S} = ∑_{j < k'_S} f'_{S,j}` of functions with
generalized exponents `λ_{S,j}`, `λ'_{S,j}` and polynomial degrees at most `n`
(`HasPolynomialOrbit`), and let `ω ∈ 𝔞_{0,ℂ}^*` lie on no hyperplane of `H(SP, k, k', λ, λ')`.
Then for every
`T ∈ 𝔞_0` with `c₀ < α(T)` for all simple relative roots `α` the meromorphic continuation of
`I_P(φ, ψ, τ̂_P, T, ·)` has a value at `ω` (`HasRegularizedTruncatedInnerProduct`), and there is
a function `p ∈ PE_{≤ l}(A)` on `𝔞_0` with `I_P(φ, ψ, τ̂_P, T, ω) = p(T)` for all such `T`
(`regularizedTruncatedInnerProduct`). Here `A` is the set of the forms
`T ↦ ω(T_Q − T_G) + ⟨λ_{S,j} + conj λ'_{S,j'} − 2ρ_S, (T^G)_S⟩`
(`truncatedInnerProductExponent`) for the standard parabolics `P_S ⊆ Q ⊆ P`, where `T_Q` is
the projection of `T` to `𝔞_Q` (`ArthurRelative.levelProjection`), so that
`T_Q − T_G = (T^G)_Q`. -/
def RegularizedTruncatedInnerProductPolyExpStatement : Prop :=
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
  ∃ c₀ : ℝ,
  ∃ H : ∀ (_SP : Finset (characterLattice T)) (k k' : StandardIndex F G i ν → ℕ),
      (∀ S : StandardIndex F G i ν, Fin (k S) → ComplexCharacterParameter F (𝓕.P S)) →
      (∀ S : StandardIndex F G i ν, Fin (k' S) → ComplexCharacterParameter F (𝓕.P S)) →
      Finset (V T × ℂ),
    (∀ SP k k' lam lam', ∀ h ∈ H SP k k' lam lam', h.1 ≠ 0) ∧
  ∀ b n : ℕ, ∃ l : ℕ,
  ∀ (SP : Finset (characterLattice T)), SP ⊆ simpleFinset ν hG hi →
  ∀ (k k' : StandardIndex F G i ν → ℕ),
    (∀ S, k S ≤ b) → (∀ S, k' S ≤ b) →
  ∀ (lam : ∀ S : StandardIndex F G i ν, Fin (k S) → ComplexCharacterParameter F (𝓕.P S))
    (lam' : ∀ S : StandardIndex F G i ν, Fin (k' S) → ComplexCharacterParameter F (𝓕.P S)),
  ∀ (φ ψ : AdelicGroupPoints F G → ℂ),
    𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SP) φ →
    𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SP) ψ →
  ∀ (f : ∀ S : StandardIndex F G i ν, Fin (k S) → AdelicGroupPoints F G → ℂ)
    (f' : ∀ S : StandardIndex F G i ν, Fin (k' S) → AdelicGroupPoints F G → ℂ),
    (∀ S, S ≤ 𝓕.finsetIndex SP → ∀ j, 𝓕.HasPolynomialOrbit S (lam S j) n (f S j)) →
    (∀ S, S ≤ 𝓕.finsetIndex SP → ∀ j, 𝓕.HasPolynomialOrbit S (lam' S j) n (f' S j)) →
    (∀ S, S ≤ 𝓕.finsetIndex SP → 𝓕.constantTerm S φ = ∑ j, f S j) →
    (∀ S, S ≤ 𝓕.finsetIndex SP → 𝓕.constantTerm S ψ = ∑ j, f' S j) →
  ∀ ω₀ : V T →ₗ[ℝ] ℂ, (∀ h ∈ H SP k k' lam lam', ω₀ h.1 ≠ h.2) →
  let A : Set (V T →ₗ[ℝ] ℂ) :=
    {ℓ | ∃ (SQ : Finset (characterLattice T)) (_ : SQ ⊆ SP) (S : StandardIndex F G i ν)
      (_ : S ≤ 𝓕.finsetIndex SQ) (j : Fin (k S)) (j' : Fin (k' S)),
      ℓ = ω₀.comp (ArthurRelative.levelProjection hG hi ν D (SQ : Set (characterLattice T)) -
          ArthurRelative.levelProjection hG hi ν D (simpleRelativeRoots i ν)) +
        truncatedInnerProductExponent F i ν hG hi hν D S (lam S j) (lam' S j')}
  (∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) →
    ∃ v, HasRegularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SP Tp φ ψ ω₀ v) ∧
  ∃ p : V T → ℂ, Langlands.Analysis.IsPolyExpWithin A l p ∧
    ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) →
      regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SP Tp φ ψ ω₀ = p Tp

end Langlands.Global
