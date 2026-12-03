import Langlands.Global.AdelicLeviRegularizedTruncatedInnerProduct
import Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement
import Langlands.Global.AdelicSquareIntegrableInducedForms
import Langlands.Global.AdelicRelativeEisensteinImaginaryContinuationStatement
import Langlands.Global.AdelicStandardParabolicFamilyConstruction
import Langlands.Global.AdelicHarishChandraDecomposition

/-! # Regularized Levi integrals of two Eisenstein series vanish in general position

Lapid 2011, Proposition 5 (§6, p.323), for the Levi component `M_Q` of a standard parabolic
subgroup `Q`, in the form in which §7 (p.324) applies it to `J_1(T, ω)`: if `Q_1, Q_2 ⊆ Q` are
standard parabolic subgroups, not both equal to `Q`, and `E_j(μ_j) = E^Q_{Q_j}(ψ_j, μ_j)` are the
relative Eisenstein series of square-integrable forms `ψ_j ∈ 𝒜²_{Q_j}` at imaginary parameters
`μ_j ∈ i𝔞_{Q_j}^*` (given by meromorphic continuation), then for `(μ_1, μ_2)` in general position
the regularized Levi integral `∫_K I^{M_Q}(E_1(μ_1)(· k), E_2(μ_2)(· k), T, ω) dk` is holomorphic
at `ω = 0` with value `0`.

* `EisensteinRegularizedPairingVanishingStatement`: the proposition. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces

attribute [local instance] relativeImaginaryIsAffineHomLevi relativeImaginaryMonoSplit
  relativeImaginaryFintypeWeyl relativeImaginaryMonoRoot

set_option quotPrecheck false in
/-- The root presentation of the standard parabolic `L` of the family `sfam`. -/
local notation "root[" sfam "," L "]" =>
  (⟨⟨(sfam).T, (sfam).i, (sfam).ν, (L).val, (sfam).f L⟩, (sfam).isCompatible L⟩ :
    ParabolicRootPresentation ((sfam).p L) ((sfam).l L) ((sfam).a L))

/-- **Lapid 2011, Proposition 5 (p.323), on the Levi component `M_Q`: the regularized Levi
integral of two relative Eisenstein series of square-integrable forms, one of them from a
proper parabolic subgroup of `Q`, is defined at `ω = 0` and vanishes there for parameters in
general position.**

For every number field `F`, connected reductive `G`, maximal split torus `i`, generic cocharacter
`ν`, reflection data `D`, comparison `hρ`, subgroup `K` of `G(𝔸)` with the four conditions of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`, closed matrix embedding `rho`, smooth
structure `hsmooth` and commutator datum `hcalc`, let `Q`, `Q_1`, `Q_2` be the standard parabolic
subgroups indexed by `SQ`, `S₁`, `S₂` (`Δ_0^Q = SQ.roots`), with `Q_1, Q_2 ⊆ Q`
(`S₁ ⊆ SQ`, `S₂ ⊆ SQ`) and `Q_1 ≠ Q` or `Q_2 ≠ Q`. Let `ψ₁ ∈ 𝒜²_{Q_1}`, `ψ₂ ∈ 𝒜²_{Q_2}`
(`IsSquareIntegrableInducedForm`), and let `E₁`, `E₂` be meromorphic continuations of the
relative Eisenstein series `E^Q_{Q_j}(ψ_j, μ)(g) = ∑_{γ ∈ Q_j(F) \ Q(F)} ψ_{j,μ}(γ g)`
(`ψ_{j,μ} = (hK S_j).parameterTwist ψ_j μ`). For each `g`, `μ ↦ E_j(μ)(g)` is meromorphic in
coordinates with a domain of holomorphy `D_j` having open dense imaginary trace. For every
presentation `t_j` of `Q_j` inside `Q` it equals the series `t_j.relativeEisensteinSeries` when
the parameter is sufficiently regular for the intrinsic root presentation of `Q_j ∩ M_Q` in
`M_Q`, and `E_j(μ)` is automorphic on `Q` at imaginary `μ ∈ D_j`. Let `e₁`, `e₂` be linear
coordinates on `𝔞_{Q_1}^*`, `𝔞_{Q_2}^*`, and write `μ_j = i e_j(y_j)` (`imaginaryParameter`) for
`y = (y₁, y₂)`.

Then there is a set `Z` of pairs `y` whose trace on the subspace `Y` of pairs with equal
`𝔞_G`-components (the difference of the restrictions to the torus lies in the real span of the
roots, `relativeRootSpanReal`) is closed with empty interior in `Y`, such that for every compact
set `C` of pairs there is a threshold `c₀` with the following property. For `y ∈ C ∖ Z` with
`μ_j ∈ D_j`, every Haar measure `μ_M` on `M_Q(𝔸)`, linear isomorphism
`e : ℝⁿ ≃ X^*(Q) ⊗ ℝ`, continuous compactly supported weight `β`, parameters `x₁`, `x₂` such that
the split component `A_Q` of `M_Q(𝔸)` acts on `E_1(μ_1)`, `E_2(μ_2)` by `a ↦ a^{x₁}`,
`a ↦ a^{x₂}` (the central exponents along `Q`), and every `T ∈ 𝔞_0` with `c₀ < α(T)` for all
simple relative roots `α`, the meromorphic continuation of the Levi integral
`ω ↦ ∫_K I^{M_Q}(E_1(μ_1)(· k), E_2(μ_2)(· k), T, ω) dk` is holomorphic at `ω = 0` with value
`0` (`HasRegularizedLeviTruncatedInnerProduct … 0 0`). -/
def EisensteinRegularizedPairingVanishingStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i),
  ∀ (hν : IsGenericCocharacter i ν),
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let 𝓕 := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  ∀ (D : RelativeRootReflectionData i) (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (K : Subgroup (AdelicGroupPoints F G)),
    IsMaximalCompactSubgroup F G K →
  ∀ (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν,
      IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K),
    (∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      AdelicSiegelFactors.IsSiegelAlgebraicSetup F G T i ν T₀ j →
        AdelicSiegelFactors.IsPositiveTorusCompatible F G T i ν T₀ j K) →
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsClosedSubgroup rho →
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  ∀ (SQ S₁ S₂ : ArthurTruncation.StandardIndex hG hi ν) (h₁ : S₁.1 ⊆ SQ.1) (h₂ : S₂.1 ⊆ SQ.1),
    (S₁ ≠ SQ ∨ S₂ ≠ SQ) →
  let J : StandardIndex F G i ν := 𝓕.finsetIndex SQ.1
  let L₁ : StandardIndex F G i ν :=
    ⟨S₁.roots, fun _ hα => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp S₁.2 hα)⟩
  let L₂ : StandardIndex F G i ν :=
    ⟨S₂.roots, fun _ hα => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp S₂.2 hα)⟩
  let hL₁ : L₁ ≤ J := fun _ hα =>
    ⟨h₁ hα, (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp SQ.2 (h₁ hα))⟩
  let hL₂ : L₂ ≤ J := fun _ hα =>
    ⟨h₂ hα, (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp SQ.2 (h₂ hα))⟩
  ∀ (ψ₁ ψ₂ : AdelicGroupPoints F G → ℂ),
    IsSquareIntegrableInducedForm K (hK S₁).isCompact rho hsmooth hcalc
      (Standard.parabolicHom i ν S₁.roots) (Standard.unipotentToParabolic i ν S₁.roots)
      (Standard.leviToParabolic i ν S₁.roots) ψ₁ →
    IsSquareIntegrableInducedForm K (hK S₂).isCompact rho hsmooth hcalc
      (Standard.parabolicHom i ν S₂.roots) (Standard.unipotentToParabolic i ν S₂.roots)
      (Standard.leviToParabolic i ν S₂.roots) ψ₂ →
  ∀ (t₁ : StandardParabolicFamily.NestedLeviParabolic 𝓕 L₁ J)
    (E₁ : ComplexCharacterParameter F (𝓕.P L₁) → AdelicGroupPoints F G → ℂ)
    (D₁ : Set (ComplexCharacterParameter F (𝓕.P L₁))),
    (∀ {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (𝓕.P L₁)),
      IsOpen ((imaginaryParameter F (𝓕.P L₁) ∘ e) ⁻¹' D₁) ∧
        Dense ((imaginaryParameter F (𝓕.P L₁) ∘ e) ⁻¹' D₁)) →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E₁ lam g) D₁) →
    (∃ R : ℝ, ∀ lam : ComplexCharacterParameter F (𝓕.P L₁),
      (root[𝓕.intrinsicStandardFamily J, 𝓕.intrinsicStandardIndex J L₁ hL₁]).IsRegularParameter
          ((𝓕.intrinsicStandardFamily J).isCompatible
            (𝓕.intrinsicStandardIndex J L₁ hL₁)).splitComponent.1.isSplitSubtorus.1
          𝓕.maximalSplit.isSplitSubtorus.1 R (𝓕.intrinsicNestedParameterEquiv hL₁ lam) →
        t₁.HasSummableRelativeSeries ((hK S₁).parameterTwist ψ₁ lam) ∧
        E₁ lam = t₁.relativeEisensteinSeries ((hK S₁).parameterTwist ψ₁ lam)) →
    (∀ x : RealCharacterParameter F (𝓕.P L₁),
      imaginaryParameter F (𝓕.P L₁) x ∈ D₁ →
      𝓕.IsAutomorphicOn hsmooth Kinf rho J (E₁ (imaginaryParameter F (𝓕.P L₁) x))) →
  ∀ (t₂ : StandardParabolicFamily.NestedLeviParabolic 𝓕 L₂ J)
    (E₂ : ComplexCharacterParameter F (𝓕.P L₂) → AdelicGroupPoints F G → ℂ)
    (D₂ : Set (ComplexCharacterParameter F (𝓕.P L₂))),
    (∀ {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (𝓕.P L₂)),
      IsOpen ((imaginaryParameter F (𝓕.P L₂) ∘ e) ⁻¹' D₂) ∧
        Dense ((imaginaryParameter F (𝓕.P L₂) ∘ e) ⁻¹' D₂)) →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E₂ lam g) D₂) →
    (∃ R : ℝ, ∀ lam : ComplexCharacterParameter F (𝓕.P L₂),
      (root[𝓕.intrinsicStandardFamily J, 𝓕.intrinsicStandardIndex J L₂ hL₂]).IsRegularParameter
          ((𝓕.intrinsicStandardFamily J).isCompatible
            (𝓕.intrinsicStandardIndex J L₂ hL₂)).splitComponent.1.isSplitSubtorus.1
          𝓕.maximalSplit.isSplitSubtorus.1 R (𝓕.intrinsicNestedParameterEquiv hL₂ lam) →
        t₂.HasSummableRelativeSeries ((hK S₂).parameterTwist ψ₂ lam) ∧
        E₂ lam = t₂.relativeEisensteinSeries ((hK S₂).parameterTwist ψ₂ lam)) →
    (∀ x : RealCharacterParameter F (𝓕.P L₂),
      imaginaryParameter F (𝓕.P L₂) x ∈ D₂ →
      𝓕.IsAutomorphicOn hsmooth Kinf rho J (E₂ (imaginaryParameter F (𝓕.P L₂) x))) →
  ∀ (n₁ n₂ : ℕ)
    (e₁ : (Fin n₁ → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν S₁.roots))
    (e₂ : (Fin n₂ → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν S₂.roots)),
  let Y : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
    {y | restrictToTorus F i ν S₁.roots (e₁ y.1) - restrictToTorus F i ν S₂.roots (e₂ y.2) ∈
      relativeRootSpanReal i}
  ∃ Z : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)),
    IsClosed (Y ∩ Z) ∧ Y ⊆ closure (Y \ Z) ∧
    ∀ C : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)), IsCompact C →
    ∃ c₀ : ℝ, ∀ y ∈ C, y ∉ Z →
    imaginaryParameter F _ (e₁ y.1) ∈ D₁ → imaginaryParameter F _ (e₂ y.2) ∈ D₂ →
    ∀ (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν SQ.roots))), μM.IsHaarMeasure →
    ∀ (n : ℕ) (e : (Fin n → ℝ) ≃ₗ[ℝ]
        RealCharacterParameter F (Standard.parabolicScheme i ν SQ.roots))
      (β : (Fin n → ℝ) → ℝ), Continuous β → HasCompactSupport β →
    ∀ (x₁ x₂ : ComplexCharacterParameter F (Standard.parabolicScheme i ν SQ.roots)),
      (∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F (Standard.leviScheme i ν SQ.roots),
        ∀ g : AdelicGroupPoints F G,
          E₁ (imaginaryParameter F _ (e₁ y.1))
              (map F _ G (Standard.parabolicHom i ν SQ.roots)
                (map F _ _ (Standard.leviToParabolic i ν SQ.roots) a) * g) =
            parameterPower F _ x₁ (map F _ _ (Standard.leviToParabolic i ν SQ.roots) a) *
              E₁ (imaginaryParameter F _ (e₁ y.1)) g) →
      (∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F (Standard.leviScheme i ν SQ.roots),
        ∀ g : AdelicGroupPoints F G,
          E₂ (imaginaryParameter F _ (e₂ y.2))
              (map F _ G (Standard.parabolicHom i ν SQ.roots)
                (map F _ _ (Standard.leviToParabolic i ν SQ.roots) a) * g) =
            parameterPower F _ x₂ (map F _ _ (Standard.leviToParabolic i ν SQ.roots) a) *
              E₂ (imaginaryParameter F _ (e₂ y.2)) g) →
    ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) →
      HasRegularizedLeviTruncatedInnerProduct hG hi D hK₀ hρ SQ.1 μM Tp e β x₁ x₂
        (E₁ (imaginaryParameter F _ (e₁ y.1))) (E₂ (imaginaryParameter F _ (e₂ y.2))) 0 0

end Langlands.Global
