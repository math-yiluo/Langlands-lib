import Langlands.Global.AdelicRelativeEisensteinShifts
import Langlands.Global.AdelicIntrinsicParabolicExponentRestriction
import Langlands.Global.AdelicSquareIntegrableInducedForms
import Langlands.Global.AdelicEisensteinFamilyStandardSource
import Langlands.Global.AdelicStandardBruhatPiece

/-! # Automorphy of continued relative Eisenstein series at holomorphic points

For standard parabolics `P_L ⊆ P_J` and an automorphic form `ψ` on `U_L(𝔸) M_L(F) \ G(𝔸)`, the
relative Eisenstein series `E^{P_J}_{P_L}(ψ, μ)(g) = ∑_{γ ∈ P_L(F) \ P_J(F)} ψ_μ(γ g)` is the
Eisenstein series of the Levi `M_J` for its parabolic `P_L ∩ M_J`. The statement of this module
asserts that every pointwise meromorphic continuation of these series takes automorphic values
on `U_J(𝔸) M_J(F) \ G(𝔸)` at the points of its domain of holomorphy (Bernstein–Lapid 2024,
Theorem 2.3 (1), applied to `M_J`; Mœglin–Waldspurger I.2.17). -/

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

local instance relativeHolomorphyIsAffineHomLevi : IsAffineHom (fam.M J).X.hom :=
  (fam.isCompatible J).levi.isConnectedReductive.isAffineHom

local instance relativeHolomorphyMonoSplit :
    Mono (fam.intrinsicStandardFamily J).i.hom.hom.left :=
  (fam.intrinsicStandardFamily J).maximalSplit.isSplitSubtorus.mono

local instance relativeHolomorphyFintypeWeyl :
    Fintype (relativeWeylGroup (fam.intrinsicStandardFamily J).i) :=
  @Fintype.ofFinite _ ((fam.intrinsicStandardFamily J).connectedReductive.finite_relativeWeylGroup _
    (fam.intrinsicStandardFamily J).maximalSplit)

local instance relativeHolomorphyMonoRoot
    (L : StandardIndex F (fam.M J) (fam.intrinsicStandardFamily J).i
      (fam.intrinsicStandardFamily J).ν) :
    Mono (CommGroupScheme.groupHom ((fam.intrinsicStandardFamily J).f L)).hom.hom.left :=
  (root[fam.intrinsicStandardFamily J, L]).mono_groupHom_f

/-- **Automorphy of continued relative Eisenstein series at holomorphic points**
(Bernstein–Lapid 2024, Theorem 2.3 (1), applied to the Levi `M_J`; Mœglin–Waldspurger I.2.17).
Let `P_L ⊆ P_J` be standard parabolics, presented by `t` as the pullback of a parabolic of
`M_J`, let `K` be a maximal compact subgroup with the Iwasawa property for the minimal standard
parabolic and for `P_L`, with maximal compact Levi pullbacks, and let `ψ` be automorphic on
`U_L(𝔸) M_L(F) \ G(𝔸)`. Let `E` be a function of the full parameter `μ ∈ X^*(P_L) ⊗ ℂ` such
that `μ ↦ E(μ)(g)` is meromorphic in coordinates with domain of holomorphy `D` for every `g`,
and such that, for some `R`, `E(μ)` is the relative series `∑_{γ ∈ P_L(F) \ P_J(F)} ψ_μ(γ g)`
whenever the parameter of the intrinsic parabolic `P_L ∩ M_J` of `M_J` corresponding to `μ` is
`R`-regular for the intrinsic root presentation. Then `E(μ)` is automorphic on
`U_J(𝔸) M_J(F) \ G(𝔸)` for `K_∞ = K ∩ G(𝔸_∞)` and `rho` at every `μ ∈ D`. -/
def RelativeEisensteinHolomorphyAutomorphyStatement : Prop :=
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
      fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho L ψ →
    ∀ (E : ComplexCharacterParameter F (fam.P L) → AdelicGroupPoints F G → ℂ)
      (D : Set (ComplexCharacterParameter F (fam.P L))),
      (∀ g, IsMeromorphicInCoordinatesOn (fun mu => E mu g) D) →
      (∃ R : ℝ, ∀ mu : ComplexCharacterParameter F (fam.P L),
        (root[fam.intrinsicStandardFamily J, fam.intrinsicStandardIndex J L hLJ]).IsRegularParameter
            ((fam.intrinsicStandardFamily J).isCompatible
              (fam.intrinsicStandardIndex J L hLJ)).splitComponent.1.isSplitSubtorus.1
            fam.maximalSplit.isSplitSubtorus.1 R (fam.intrinsicNestedParameterEquiv hLJ mu) →
          E mu = t.relativeEisensteinSeries (hKL.parameterTwist ψ mu)) →
      ∀ mu ∈ D,
        fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho J (E mu)

end IntrinsicInstances

end Langlands.Global
