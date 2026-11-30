import Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement
import Langlands.Global.AdelicStandardParabolicFamilyConstruction
import Langlands.Global.AdelicHarishChandraDecomposition
import Langlands.Global.ArthurSiegelSets

/-! # Relatively truncated automorphic forms are rapidly decreasing on Siegel sets

Arthur 2005, Proposition 13.2(a) (p.71; Arthur 1980, Lemma 1.4, pp.95–96), for the Levi subgroup
`M_R` of a standard parabolic subgroup `R`, written on `G(𝔸)` with the relative truncation
`Λ^{T,R}` (Arthur 2005, p.73; Lapid 2011, p.312): for an automorphic form `φ ∈ 𝒜_R` (on
`R(F) U_R(𝔸) \ G(𝔸)`) the function `Λ^{T,R} φ` decreases rapidly in the directions of `𝔞_0^R`
on every Siegel set `S^R(T_1, ω)` (Arthur 1978, §6, p.941) and grows at most polynomially in
the height in the remaining directions.

* `RelativeTruncationRapidDecayStatement`: the proposition. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces

/-- **Arthur 2005, Proposition 13.2(a) (p.71) for the Levi subgroup `M_R`: relatively truncated
automorphic forms are rapidly decreasing on Siegel sets.**

For every number field `F`, connected reductive `G`, maximal split torus `i`, generic cocharacter
`ν` (with the canonical standard parabolic family `𝓕`), reflection data `D`, comparison `hρ`,
subgroup `K` of `G(𝔸)` with the four conditions of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`, closed matrix embedding `rho` and
smooth structure `hsmooth`, there is a threshold `c₀` with the following property. For every
standard parabolic `R` (with `Δ_0^R = SR`), every automorphic form `φ ∈ 𝒜_R` (on
`R(F) U_R(𝔸) \ G(𝔸)`, for `rho` and `K_∞ = K ∩ G(F_∞)`), every `T ∈ 𝔞_0` with `c₀ < α(T)` for
all simple relative roots `α`, and every Siegel set `S^R(T_1, ω)` with the compact subgroup `K`,
there is an exponent `r` such that for every `n` there is `B` with
`|Λ^{T,R} φ(x)| ≤ B ‖x‖^r e^{−n ∑_{β ∈ Δ_0^R} β(H_0(x))}` for every `x ∈ S^R(T_1, ω)`. Here
`‖x‖` is the height `RepresentationGrowth.adelicSourceNorm` of `rho`. -/
def RelativeTruncationRapidDecayStatement : Prop :=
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
  ∀ (SR : Finset (characterLattice T)), SR ⊆ simpleFinset ν hG hi →
  ∀ (φ : AdelicGroupPoints F G → ℂ),
    𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SR) φ →
  ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) →
  ∀ C : AdelicSiegelFactors.CompactFactors F G (Standard.unipotentScheme i ν ∅)
      (Standard.leviScheme i ν ∅),
    C.compactSubgroup = K →
  ∀ T₁ : V T, ∃ r : ℝ, ∀ n : ℕ, ∃ B : ℝ,
    ∀ x ∈ siegelSet hi hK₀ hρ C SR T₁,
      ‖relativeTruncation hG hi D hK₀ hρ SR Tp φ x‖ ≤
        B * RepresentationGrowth.adelicSourceNorm F G rho x ^ r *
          Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (height hi hK₀ hρ x))

end Langlands.Global
