import Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement
import Langlands.Global.AdelicStandardParabolicFamilyConstruction
import Langlands.Global.AdelicHarishChandraDecomposition
import Langlands.Global.AdelicGroupNormOneFunctorial
import Langlands.GroupScheme.Rational.ArthurRelativeGammaPrime
import Langlands.Global.AdelicIntrinsicStandardFamily
import Langlands.Global.AdelicParabolicPeriodVanishing

/-! # Integrability of the unfolded Levi pairing of a `Γ'` term

Let `R ⊆ Q` be standard parabolic subgroups, `φ`, `ψ ∈ 𝒜_Q`, `g ∈ G(𝔸)` and `T_1 ∈ 𝔞_0` regular
enough. Unfolding the sum over `R(F) \ Q(F)` in the Levi pairing of a term of Arthur's `Γ'`
expansion turns it into an integral over `(R ∩ M_Q)(F) \ M_Q(𝔸)¹`. This module states that the
unfolded integrand
`m ↦ Λ^{T_1,R} φ(m g) Γ'^Q_R(H_0(m g) − T_1, X) conj(ψ(m g))`
is integrable there, for every `X ∈ 𝔞_0` (Arthur 1981, *The trace formula in invariant form*, §2,
pp.16–17; Lapid 2011, §5.1, p.318). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces

/-- **Integrability of the unfolded `Γ'` term.** For the canonical standard parabolic family and
the compact-subgroup, matrix-embedding and smoothness data of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`, there is `c₀` such that for standard
`R ⊆ Q`, every Haar measure on `M_Q(𝔸)¹`, all `φ`, `ψ ∈ 𝒜_Q`, `g ∈ G(𝔸)`, `T_1` with
`α(T_1) > c₀` for the simple roots and `X ∈ 𝔞_0`, the function
`m ↦ Λ^{T_1,R} φ(ι(m) g) Γ'^Q_R(H_0(ι(m) g) − T_1, X) conj(ψ(ι(m) g))`
on the quotient of `M_Q(𝔸)¹` by the norm-one rational points of the standard parabolic
`R ∩ M_Q` of `M_Q` is integrable. Here `ι : M_Q → G` is the Levi embedding and the measure is the
quotient of the Haar measure. -/
def RelativeTruncationGammaTermIntegrableStatement : Prop :=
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
  ∃ c₀ : ℝ,
  ∀ (SQ : Finset (characterLattice T)), SQ ⊆ simpleFinset ν hG hi →
  ∀ (SR : Finset (characterLattice T)), SR ⊆ SQ →
  ∀ (hle : 𝓕.finsetIndex SR ≤ 𝓕.finsetIndex SQ),
  ∀ (μM : Measure (normOneSubgroup F (𝓕.M (𝓕.finsetIndex SQ)))), μM.IsHaarMeasure →
  ∀ (φ ψ : AdelicGroupPoints F G → ℂ),
    𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ) φ →
    𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ) ψ →
  ∀ (g : AdelicGroupPoints F G) (T₁ : V T), (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α T₁) →
  ∀ X : V T,
    Integrable (fun x : LeftCosetSpace (parabolicRationalNormOneSubgroup
        ((𝓕.intrinsicStandardFamily (𝓕.finsetIndex SQ)).p
          (𝓕.intrinsicStandardIndex (𝓕.finsetIndex SQ) (𝓕.finsetIndex SR) hle))) =>
      relativeTruncation hG hi D hK₀ hρ SR T₁ φ
          (map F (𝓕.M (𝓕.finsetIndex SQ)) G (𝓕.l (𝓕.finsetIndex SQ) ≫ 𝓕.p (𝓕.finsetIndex SQ))
            (x.out : AdelicGroupPoints F (𝓕.M (𝓕.finsetIndex SQ))) * g) *
        (ArthurRelative.gammaPrime hG hi ν D SR SQ
          (height hi hK₀ hρ
            (map F (𝓕.M (𝓕.finsetIndex SQ)) G (𝓕.l (𝓕.finsetIndex SQ) ≫ 𝓕.p (𝓕.finsetIndex SQ))
              (x.out : AdelicGroupPoints F (𝓕.M (𝓕.finsetIndex SQ))) * g) - T₁) X : ℂ) *
        (starRingEnd ℂ) (ψ
          (map F (𝓕.M (𝓕.finsetIndex SQ)) G (𝓕.l (𝓕.finsetIndex SQ) ≫ 𝓕.p (𝓕.finsetIndex SQ))
            (x.out : AdelicGroupPoints F (𝓕.M (𝓕.finsetIndex SQ))) * g)))
      (LeftCosetSpace.discreteQuotientMeasure _
        (isDiscrete_parabolicRationalNormOneSubgroup _) μM)

end Langlands.Global
