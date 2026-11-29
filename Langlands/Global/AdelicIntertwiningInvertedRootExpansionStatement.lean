import Langlands.Global.AdelicIntertwiningInvertedRootStatement

/-! # Inverted-root expansion of intertwining operators

Bernstein–Lapid, Theorem 2.3 (3) and (6) with §8.6, for an element of `W(P_{I'}, P_J)` between
standard parabolics: the intertwining operator `M(n, μ) φ'` is a finite combination of
automorphic forms along `P_J` whose coefficients are meromorphic in `μ` with singularities only
along the hyperplanes of the roots of `A_{I'}` in `U_{I'}` inverted by `n`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Analysis.Meromorphic Langlands.Aubert.General.RationalPointFamily

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- **Inverted-root expansion of intertwining operators** (derived from Bernstein–Lapid,
Theorem 2.3 (3) and (6) with §8.6, number field case). In the setting of
`IntertwiningInvertedRootCuspidalTestContinuationStatement` (standard parabolic family `𝓕`,
maximal compact `K` in good position, closed embedding `rho`), let `I'`, `J` be standard indices,
let `(n, c)` be an element of `W(P_{I'}, P_J)` given by a rational point `n` normalizing the
maximal split torus, let `π` be a retraction of the Levi of `P_J`, and let `φ'` be automorphic on
`U_{I'}(𝔸) M_{I'}(F) \ G(𝔸)`. Then there are finitely many automorphic forms `Φ i` on
`U_J(𝔸) M_J(F) \ G(𝔸)` and scalar functions `coeff i` on `X^*(P_{I'}) ⊗ ℂ`, meromorphic in
linear coordinates with one domain `D` and with poles along the hyperplanes of the root forms of
the roots of `A_{I'}` in `U_{I'}` inverted by `n`, such that
`M(n, μ) φ' (g) = ∑ i, coeff i μ * Φ i g` for every `g` whenever `Re μ` is sufficiently regular
for all roots of `A_{I'}` in `U_{I'}`. -/
def IntertwiningInvertedRootExpansionStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (𝓕 : StandardParabolicFamily F G) [Fintype (relativeWeylGroup 𝓕.i)]
    [∀ J, Mono (CommGroupScheme.groupHom (𝓕.f J)).hom.hom.left]
    (K : Subgroup (AdelicGroupPoints F G))
    (h₀ : IsIwasawaCompact (𝓕.p ⟨∅, Set.empty_subset _⟩) K),
    IsMaximalCompactSubgroup F G K →
    (∀ J : StandardIndex F G 𝓕.i 𝓕.ν, IsMaximalCompactSubgroup F (𝓕.M J)
      (K.comap (AdelicGroupPoints.map F (𝓕.M J) G (𝓕.l J ≫ 𝓕.p J)).toMonoidHom)) →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom), IsClosedSubgroup rho →
      ∀ (I' J : StandardIndex F G 𝓕.i 𝓕.ν) (n : normalizerPoints 𝓕.i)
        (c : 𝓕.M J ⟶ 𝓕.M I') (π : 𝓕.P J ⟶ 𝓕.M J),
        IsWeylConjugation (𝓕.p I') (𝓕.l I') (𝓕.p J) (𝓕.l J) n.val c →
        𝓕.l J ≫ π = 𝟙 (𝓕.M J) →
        ∀ φ' : AdelicGroupPoints F G → ℂ,
          𝓕.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho I' φ' →
          ∃ (k : ℕ) (Φ : Fin k → AdelicGroupPoints F G → ℂ)
            (coeff : Fin k → ComplexCharacterParameter F (𝓕.P I') → ℂ)
            (D : Set (ComplexCharacterParameter F (𝓕.P I'))),
            (∀ i, 𝓕.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho J
              (Φ i)) ∧
            (∀ i, IsMeromorphicInCoordinatesOn (coeff i) D) ∧
            (∀ i, HasRootHyperplanePoles
              ((𝓕.rootPresentation I').rootFunctional
                (𝓕.isCompatible I').splitComponent.isCentralSplitTorus.1.1
                𝓕.maximalSplit.isSplitSubtorus.1)
              (𝓕.invertedRoots I' n) (coeff i) D) ∧
            ∃ R : ℝ, ∀ mu, (𝓕.rootPresentation I').IsRegularParameter
                (𝓕.isCompatible I').splitComponent.isCentralSplitTorus.1.1
                𝓕.maximalSplit.isSplitSubtorus.1 R mu → ∀ g,
              (𝓕.isIwasawaCompact_of_minimal h₀ I').intertwiningOperator
                  (𝓕.isIwasawaCompact_of_minimal h₀ J) (𝓕.iU I') (𝓕.l I') (𝓕.iU J) c π n.val
                  φ' mu g =
                ∑ i, coeff i mu * Φ i g

end Langlands.Global
