import Langlands.Correspondence.Laumon.LocalFourierOriginPhaseLift
import Langlands.Correspondence.Laumon.LocalFourierOriginPhaseInputs
import Langlands.Correspondence.Laumon.LocalFourierGlobalMonodromyInputs

/-!
# Inputs of the finite-origin phase at `∞'` as a natural lisse lift

`LocalFourierOriginPhaseLiftStatement` (module `LocalFourierOriginPhaseLift`) describes the
generic monodromy at `∞'` of the Fourier transform of a perverse complex `K` on the affine line,
lisse on `𝔾_m` and tame at `∞`, as the local Fourier transform `F^(0,∞')` of the vanishing cycles
of `K` at the origin, naturally in `K` (Laumon 1987, Proposition (2.3.3.1) (iii), printed p. 161,
and Lemme (2.4.2.1) (i) and (iii), printed p. 162). Laumon's (2.3.3.1) (iii) is an isomorphism
"fonctoriel en `K`": it starts from the canonical identification of the generic stalk at `∞'` of
the transform with the stalk at the special point of its nearby cycles on the henselian trait at
`∞'` (SGA 7 XIII, Proposition (2.1.4), printed p. 100).

This module states that identification in a form natural in `K`
(`InfiniteFourierTargetMonodromyNaturalStatement`), the strengthening of
`InfiniteFourierTargetMonodromyStatement` (module `LocalFourierGlobalMonodromyInputs`) by a
naturality clause, and the reduction of `LocalFourierOriginPhaseLiftStatement` to it and to four
statements of the Library (`LocalFourierOriginPhaseLiftReductionStatement`). It states these two
propositions and does not prove them; it proves that the natural form implies
`InfiniteFourierTargetMonodromyStatement` (`infiniteFourierTargetMonodromy_of_natural`).
-/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

/-- **The generic monodromy of the transform at `∞'` is its nearby stalk, naturally in the
input** (SGA 7 XIII, Proposition (2.1.4), printed p. 100; Laumon 1987, Proposition (2.3.3.1)
(iii), printed p. 161). For a finite field `k`, a prime `ℓ ≠ char k`, an additive character `ψ`
and a degree `n`, there is for every bounded constructible `K` on the affine line a linear
isomorphism `θ K` from the field monodromy of `𝓗ⁿ(𝓕ψ(K))|η'_∞'` (the lisse sheaf
`(lineEndCohomologyFunctor k ℓ .dualInfinity n).obj (𝓕ψ K)`) onto the degree-`n` stalk at `s̄` of
the nearby cycles `Ψ_{S_∞}(M̄_K)` of the compactified transform on the henselian trait at `∞'`,
such that every `θ K` intertwines the arithmetic Galois actions and the family is natural: for
every morphism `g : K ⟶ K'`, `θ K'` carries the stalk map of `𝓗ⁿ(𝓕ψ(g))|η'_∞'` to the map of
nearby stalks induced by `g`. -/
def InfiniteFourierTargetMonodromyNaturalStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)) (n : ℤ),
    ∃ θ : ∀ K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧,
        fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
            ((lineEndCohomologyFunctor k ℓ .dualInfinity n).obj
              ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K)) ≃ₗ[PadicAlgCl ℓ]
          (localFourierStalkScalars ℓ).obj
            (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ) (𝟙 (Spec (.of (endRing k))))
              (infiniteFourierTargetNearbyCycles ℓ ψ K) (finiteFourierTargetPoint k) n),
      (∀ K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧,
        IsLocalFourierStalkIdentification ℓ
          (fun σ => (DerivedCategory.homologyFunctor _ n).map
            (rationalPointStalkAction (Profinite.padicAlgClRingObj ℓ)
              (infiniteFourierTargetNearbyCycles ℓ ψ K)
              (nearbyCyclesAction (Profinite.padicAlgClRingObj ℓ) (𝟙 (Spec (.of (endRing k))))
                (infiniteFourierTargetComplex ℓ ψ K))
              (Spec.map (CommRingCat.ofHom (endResidue k))) (Category.comp_id _) σ))
          (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
            ((lineEndCohomologyFunctor k ℓ .dualInfinity n).obj
              ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K)))
          (θ K)) ∧
      ∀ (K K' : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (g : K ⟶ K') x,
        θ K' (lisseStalkMap ℓ (endField k) (endGenericClosure k)
            ((lineEndCohomologyFunctor k ℓ .dualInfinity n).map
              ((boundedConstructibleArithmeticFourier k ℓ ψ).map g)) x) =
          ((localFourierStalkScalars ℓ).map ((DerivedCategory.homologyFunctor _ n).map
            (pointComplexMap (Profinite.padicAlgClRingObj ℓ)
              (L((finiteFourierTargetPoint k)^*⟦Profinite.padicAlgClRingObj ℓ⟧).map
                (((traitNearbyModel (endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))).nearbyCycles
                    (Profinite.padicAlgClRingObj ℓ)).map
                  (L((strictChartProjection (endStrictRingHom k)
                      (𝟙 (Spec (.of (endRing k)))))^*⟦Profinite.padicAlgClRingObj ℓ⟧).map
                    (infiniteFourierTargetComplexMap ℓ ψ g))))))).hom (θ K x)

/-- The natural identification implies the identification object by object: the lisse sheaf
`(lineEndCohomologyFunctor k ℓ .dualInfinity n).obj (𝓕ψ K)` is, by definition,
`infinityEndLisseSheaf k ℓ (𝓕ψ K) n`. -/
theorem infiniteFourierTargetMonodromy_of_natural
    (h : InfiniteFourierTargetMonodromyNaturalStatement.{u}) :
    InfiniteFourierTargetMonodromyStatement.{u} := by
  intro k _ _ ℓ _ _ ψ K n
  obtain ⟨θ, hθ, -⟩ := h k ℓ ψ n
  exact ⟨θ K, hθ K⟩

/-- **Reduction of the finite-origin phase lift to its inputs.** The natural identification of
the generic monodromy at `∞'` with the nearby stalk
(`InfiniteFourierTargetMonodromyNaturalStatement`), the singular points of `𝔾_m` on the chart at
`∞'` (`InfiniteFourierGmSingularPointsStatement`), Laumon's chart comparison for arbitrary
morphisms of source complexes (`LocalFourierChartFunctorialComparisonStatement`), Laumon's chart
comparison (2.4.2.1) on the three pointed charts (`LocalFourierChartComparisonStatement`) and the
local Fourier transforms of tame inputs (`LocalFourierTameVanishingStatement`) imply
`LocalFourierOriginPhaseLiftStatement`. -/
def LocalFourierOriginPhaseLiftReductionStatement : Prop :=
  InfiniteFourierTargetMonodromyNaturalStatement.{u} →
    InfiniteFourierGmSingularPointsStatement.{u} →
      LocalFourierChartFunctorialComparisonStatement.{u} →
        LocalFourierChartComparisonStatement.{u} →
          LocalFourierTameVanishingStatement.{u} →
            LocalFourierOriginPhaseLiftStatement.{u, v, w}

end Langlands.Henniart.Laumon
