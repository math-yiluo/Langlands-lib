import Langlands.Global.AdelicIntertwiningInvertedRootStatement

/-! # Convergence of intertwining integrals on the inverted-root tube

Bernstein–Lapid §2.2 (after Mœglin–Waldspurger II.1.6 (iv), stated there for a fixed inducing
representation): the integral defining `M(n, μ) φ'` converges absolutely as soon as `Re μ` is
sufficiently regular for the roots inverted by `n` alone. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Analysis.Meromorphic Langlands.Aubert.General.RationalPointFamily

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- **Convergence of intertwining integrals on the inverted-root tube** (Bernstein–Lapid §2.2;
Mœglin–Waldspurger, II.1.6, Remark and Proposition (i), (iv)). In the setting of
`IntertwiningInvertedRootCuspidalTestContinuationStatement`, let `I'`, `J` be standard indices,
let `(n, c)` be an element of `W(P_{I'}, P_J)` given by a rational point `n` normalizing the
maximal split torus, and let `φ'` be automorphic on `U_{I'}(𝔸) M_{I'}(F) \ G(𝔸)`. Then there is
a bound `R` such that, for every parameter `μ ∈ X^*(P_{I'}) ⊗ ℂ` that is `R`-regular for the
roots inverted by `n` (`IsInvertedRootRegular`) and every `g ∈ G(𝔸)`, the integrand
`v ↦ φ'_μ(n⁻¹ v g)` of the intertwining integral is integrable on
`(U_J(F) ∩ n U_{I'}(𝔸) n⁻¹) \ U_J(𝔸)`. -/
def IntertwiningInvertedRootIntegrabilityStatement : Prop :=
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
        (c : 𝓕.M J ⟶ 𝓕.M I'),
        IsWeylConjugation (𝓕.p I') (𝓕.l I') (𝓕.p J) (𝓕.l J) n.val c →
        ∀ φ' : AdelicGroupPoints F G → ℂ,
          𝓕.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho I' φ' →
          ∃ R : ℝ, ∀ mu, 𝓕.IsInvertedRootRegular I' n R mu → ∀ g,
            Integrable ((𝓕.isIwasawaCompact_of_minimal h₀ I').intertwiningIntegrand
                (𝓕.iU I') (𝓕.iU J ≫ 𝓕.p J) n.val φ' mu g)
              (intertwiningMeasure F (𝓕.p I') (𝓕.iU I') (𝓕.iU J ≫ 𝓕.p J)
                (innerAdelicPoint F G n.val))

end Langlands.Global
