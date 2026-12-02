import Langlands.Global.AdelicRelativeEisensteinImaginaryContinuationStatement

/-! # Constant terms of continued relative Eisenstein series

For standard parabolics `P_L ⊆ P_J`, a function `E(μ)` of the parameter `μ` of `P_L` that is
meromorphic in `μ` pointwise on `G(𝔸)`, with domain of holomorphy `D`, and that equals the
relative Eisenstein series `E^{P_J}_{P_L}(ψ, μ)` of a square-integrable induced form `ψ` where
the parameter is regular, is a continuous function on `U_J(𝔸) M_J(F) \ G(𝔸)` at every point of
`D`, and its constant terms along the standard parabolics `R ⊆ P_J` are meromorphic in `μ` with
the same domain of holomorphy `D`. This is the meromorphic continuation of Eisenstein series of
the Levi `M_J` with values in functions of uniform moderate growth (Bernstein–Lapid 2024,
Theorem 2.3), read through the constant term at a point, a continuous linear functional on
these spaces. This file states the proposition and does not prove it. -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

attribute [local instance] relativeImaginaryIsAffineHomLevi relativeImaginaryMonoSplit
  relativeImaginaryFintypeWeyl relativeImaginaryMonoRoot

/-- **Constant terms of continued relative Eisenstein series** (Bernstein–Lapid 2024,
Theorem 2.3, applied to the Levi `M_J`). Let `P_L ⊆ P_J` be standard parabolics, presented by
`t` as the pullback of a parabolic of `M_J`, let `K` be a maximal compact subgroup with the
Iwasawa property for the minimal standard parabolic and for `P_L`, with maximal compact Levi
pullbacks, and let `ψ` be a square-integrable induced form on `P_L`. Let `E` be a function of
the full parameter `μ ∈ X^*(P_L) ⊗ ℂ` and `D` a set of parameters such that `μ ↦ E(μ)(g)` is
meromorphic in coordinates with domain of holomorphy `D` for every `g`, and such that, for some
`R`, wherever the parameter of the intrinsic parabolic `P_L ∩ M_J` of `M_J` corresponding to
`μ` is `R`-regular, the relative series `∑_{γ ∈ P_L(F) \ P_J(F)} ψ_μ(γ g)` is absolutely
summable at every `g` and `E(μ)` is its sum. Then:

* for every `μ ∈ D`, `E(μ)` is continuous and left invariant under `U_J(𝔸) M_J(F)`;
* for every standard `R ≤ J` and every `g`, the constant term `μ ↦ E(μ)_R(g)` along `P_R` is
  meromorphic in coordinates with domain of holomorphy `D`. -/
def RelativeEisensteinConstantTermMeromorphyStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (L J : StandardIndex F G fam.i fam.ν) (hLJ : L ≤ J)
    (t : StandardParabolicFamily.NestedLeviParabolic fam L J)
    (K : Subgroup (AdelicGroupPoints F G)) (hKL : IsIwasawaCompact (fam.p L) K),
    IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K →
    IsMaximalCompactSubgroup F G K →
    (∀ L', IsMaximalCompactSubgroup F (fam.M L')
      (K.comap (map F (fam.M L') G (fam.l L' ≫ fam.p L')).toMonoidHom)) →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom),
      IsClosedSubgroup rho →
    ∀ ψ : AdelicGroupPoints F G → ℂ,
      IsSquareIntegrableInducedForm K hKL.isCompact rho hsmooth
        (adelicDifferentialCommutator_of_smooth F G hsmooth) (fam.p L) (fam.iU L) (fam.l L) ψ →
    ∀ (E : ComplexCharacterParameter F (fam.P L) → AdelicGroupPoints F G → ℂ)
      (D : Set (ComplexCharacterParameter F (fam.P L))),
      (∀ g, IsMeromorphicInCoordinatesOn (fun mu => E mu g) D) →
      (∃ R : ℝ, ∀ mu : ComplexCharacterParameter F (fam.P L),
        (⟨⟨(fam.intrinsicStandardFamily J).T, (fam.intrinsicStandardFamily J).i,
            (fam.intrinsicStandardFamily J).ν, (fam.intrinsicStandardIndex J L hLJ).val,
            (fam.intrinsicStandardFamily J).f (fam.intrinsicStandardIndex J L hLJ)⟩,
          (fam.intrinsicStandardFamily J).isCompatible (fam.intrinsicStandardIndex J L hLJ)⟩ :
          ParabolicRootPresentation
            ((fam.intrinsicStandardFamily J).p (fam.intrinsicStandardIndex J L hLJ))
            ((fam.intrinsicStandardFamily J).l (fam.intrinsicStandardIndex J L hLJ))
            ((fam.intrinsicStandardFamily J).a (fam.intrinsicStandardIndex J L hLJ))).IsRegularParameter
            ((fam.intrinsicStandardFamily J).isCompatible
              (fam.intrinsicStandardIndex J L hLJ)).splitComponent.1.isSplitSubtorus.1
            fam.maximalSplit.isSplitSubtorus.1 R (fam.intrinsicNestedParameterEquiv hLJ mu) →
          t.HasSummableRelativeSeries (hKL.parameterTwist ψ mu) ∧
          E mu = t.relativeEisensteinSeries (hKL.parameterTwist ψ mu)) →
      (∀ mu ∈ D, Continuous (E mu) ∧
        IsLeftInvariantUnder F G (parabolicQuotientSubgroup F (fam.p J) (fam.iU J) (fam.l J))
          (E mu)) ∧
      ∀ R : StandardIndex F G fam.i fam.ν, R ≤ J → ∀ g : AdelicGroupPoints F G,
        IsMeromorphicInCoordinatesOn (fun mu => fam.constantTerm R (E mu) g) D

end Langlands.Global
