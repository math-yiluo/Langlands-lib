import Langlands.Global.AdelicRelativeEisensteinShifts
import Langlands.Global.AdelicIntrinsicParabolicExponentRestriction
import Langlands.Global.AdelicSquareIntegrableInducedForms
import Langlands.Global.AdelicEisensteinFamilyStandardSource
import Langlands.Global.AdelicStandardBruhatPiece

/-! # Imaginary-axis continuation of relative Eisenstein series

For standard parabolics `P_L ⊆ P_J`, the relative Eisenstein series
`E^{P_J}_{P_L}(ψ, μ)(g) = ∑_{γ ∈ P_L(F) \ P_J(F)} ψ_μ(γ g)` of a square-integrable induced form
`ψ` on `P_L` is the Eisenstein series of the Levi `M_J` for its parabolic `P_L ∩ M_J`. Its
defining sum converges when the parameter, read in the intrinsic root presentation of
`P_L ∩ M_J` in `M_J`, is sufficiently regular. The statement of this module asserts the
meromorphic continuation of these series, holomorphic on a domain containing the imaginary
axis, with automorphic values on `U_J(𝔸) M_J(F) \ G(𝔸)` at imaginary parameters
(Bernstein–Lapid 2024, Theorem 2.3; Lapid 2011, Proposition 6, applied to `M_J`;
Mœglin–Waldspurger II.1.7 and IV.1.11). -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

section IntrinsicInstances

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {J : StandardIndex F G fam.i fam.ν}

local notation "root[" sfam "," L "]" =>
  (⟨⟨(sfam).T, (sfam).i, (sfam).ν, (L).val, (sfam).f L⟩, (sfam).isCompatible L⟩ :
    ParabolicRootPresentation ((sfam).p L) ((sfam).l L) ((sfam).a L))

local instance relativeImaginaryIsAffineHomLevi : IsAffineHom (fam.M J).X.hom :=
  (fam.isCompatible J).levi.isConnectedReductive.isAffineHom

local instance relativeImaginaryMonoSplit :
    Mono (fam.intrinsicStandardFamily J).i.hom.hom.left :=
  (fam.intrinsicStandardFamily J).maximalSplit.isSplitSubtorus.mono

local instance relativeImaginaryFintypeWeyl :
    Fintype (relativeWeylGroup (fam.intrinsicStandardFamily J).i) :=
  @Fintype.ofFinite _ ((fam.intrinsicStandardFamily J).connectedReductive.finite_relativeWeylGroup _
    (fam.intrinsicStandardFamily J).maximalSplit)

local instance relativeImaginaryMonoRoot
    (L : StandardIndex F (fam.M J) (fam.intrinsicStandardFamily J).i
      (fam.intrinsicStandardFamily J).ν) :
    Mono (CommGroupScheme.groupHom ((fam.intrinsicStandardFamily J).f L)).hom.hom.left :=
  (root[fam.intrinsicStandardFamily J, L]).mono_groupHom_f

/-- **Imaginary-axis continuation of relative Eisenstein series** (Bernstein–Lapid 2024,
Theorem 2.3; Lapid 2011, Proposition 6; Mœglin–Waldspurger II.1.7 and IV.1.11, all applied to
the Levi `M_J`). Let `P_L ⊆ P_J` be standard parabolics, presented by `t` as the pullback of a
parabolic of `M_J`, let `K` be a maximal compact subgroup with the Iwasawa property for the
minimal standard parabolic and for `P_L`, with maximal compact Levi pullbacks, and let `ψ` be a
square-integrable induced form on `P_L`. Then there are a function `E` of the full parameter
`μ ∈ X^*(P_L) ⊗ ℂ` and a domain `D ⊇ i 𝔞_{P_L}^*` such that:

* `μ ↦ E(μ)(g)` is meromorphic in coordinates with domain of holomorphy `D`, for every `g`;
* for some `R`, whenever the parameter of the intrinsic parabolic `P_L ∩ M_J` of `M_J`
  corresponding to `μ` is `R`-regular for the intrinsic root presentation, the relative series
  `∑_{γ ∈ P_L(F) \ P_J(F)} ψ_μ(γ g)` is absolutely summable at every `g` and `E(μ)` is its sum;
* at every imaginary parameter, `E(μ)` is automorphic on `U_J(𝔸) M_J(F) \ G(𝔸)` for
  `K_∞ = K ∩ G(𝔸_∞)` and `rho`. -/
def RelativeEisensteinImaginaryContinuationStatement : Prop :=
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
    ∃ (E : ComplexCharacterParameter F (fam.P L) → AdelicGroupPoints F G → ℂ)
      (D : Set (ComplexCharacterParameter F (fam.P L))),
      Set.range (imaginaryParameter F (fam.P L)) ⊆ D ∧
      (∀ g, IsMeromorphicInCoordinatesOn (fun mu => E mu g) D) ∧
      (∃ R : ℝ, ∀ mu : ComplexCharacterParameter F (fam.P L),
        (root[fam.intrinsicStandardFamily J, fam.intrinsicStandardIndex J L hLJ]).IsRegularParameter
            ((fam.intrinsicStandardFamily J).isCompatible
              (fam.intrinsicStandardIndex J L hLJ)).splitComponent.1.isSplitSubtorus.1
            fam.maximalSplit.isSplitSubtorus.1 R (fam.intrinsicNestedParameterEquiv hLJ mu) →
          t.HasSummableRelativeSeries (hKL.parameterTwist ψ mu) ∧
          E mu = t.relativeEisensteinSeries (hKL.parameterTwist ψ mu)) ∧
      ∀ x : RealCharacterParameter F (fam.P L),
        fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho J
          (E (imaginaryParameter F (fam.P L) x))

end IntrinsicInstances

end Langlands.Global
