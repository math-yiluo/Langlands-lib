import Langlands.Global.AdelicRegularizedTruncatedInnerProduct
import Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement
import Langlands.Global.AdelicStandardParabolicFamilyConstruction
import Langlands.Global.AdelicHarishChandraDecomposition

/-! # Basic properties of the regularized inner product of truncated automorphic forms

Lapid 2011, §5.2 (p.320), after Jacquet–Lapid–Rogawski 1999: for automorphic forms `φ`, `ψ ∈ 𝒜_P`
and `T` sufficiently regular in the positive Weyl chamber (Lapid's convention, p.318), the
`ω`-twisted integral `I_P(φ, ψ, τ̂_P, T, ω)` (`twistedTruncatedInnerProduct`) converges for
`Re ω` in a suitable cone and has a meromorphic continuation in `ω`. The proposition
`RegularizedTruncatedInnerProductBasicStatement` records the properties of the regularized value
`regularizedTruncatedInnerProduct` that are used in the proof of Lapid's Lemma 5:

* the value of the continuation at a point is unique;
* the set of points where a value exists is open, and the regularized value is holomorphic there;
* once the continuation exists, it has the value of the integral wherever the integrals converge
  on an open set;
* the regularized value is sesquilinear in finite linear combinations of forms, for truncation
  parameters `T` beyond a threshold `c₀` that depends only on the group data.

The first three are stated for every `T`; they assume a value of the continuation wherever they
need one, and the existence of the continuation is not asserted. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces

/-- **Lapid 2011, §5.2 (p.320); Jacquet–Lapid–Rogawski 1999: basic properties of the
regularized inner product `I_P(φ, ψ, τ̂_P, T, ω)`.**

For every number field `F`, connected reductive `G`, maximal split torus `i`, generic cocharacter
`ν` (with the canonical standard parabolic family `𝓕`), reflection data `D`, comparison `hρ`,
subgroup `K` of `G(𝔸)` with the four conditions of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`, closed matrix embedding `rho`,
smooth structure `hsmooth` and Haar measure `μ₁` on `G(𝔸)¹`, there is a threshold `c₀` such
that for every standard parabolic `P` (with `Δ_0^P = SP`) and truncation parameter `T ∈ 𝔞_0` the
following hold, where `𝒜_P` denotes the
automorphic forms on `P(F) U_P(𝔸) \ G(𝔸)` for `rho` and `K_∞ = K ∩ G(F_∞)`, and "open" for a
subset of `𝔞_{0,ℂ}^* = Hom_ℝ(𝔞_0, ℂ)` means open in every complex linear coordinate system.

1. For `φ`, `ψ ∈ 𝒜_P`, whenever `v` is a value at `ω₀` of the meromorphic continuation
   (`HasRegularizedTruncatedInnerProduct`), it is the regularized value
   `regularizedTruncatedInnerProduct` at `ω₀`.
2. For `φ`, `ψ ∈ 𝒜_P`, the set `E` of the points `ω₀` at which a value exists is open, and the
   regularized value is holomorphic on `E` in linear coordinates.
3. For `φ`, `ψ ∈ 𝒜_P` such that the continuation has a value at some point, if the integrals
   defining `I_P` converge absolutely at every point of an open set `W ∋ ω₀`, then the value of
   the integral at `ω₀` is a value of the continuation at `ω₀`.
4. If `c₀ < α(T)` for every simple relative root `α`: for finite families `φ_a`, `ψ_b` in `𝒜_P`
   and scalars `c_a`, `d_b`, if every pair `φ_a`, `ψ_b` has the value `v_{ab}` at `ω₀`, then
   `∑_a c_a φ_a`, `∑_b d_b ψ_b` have the value `∑_{a,b} c_a conj(d_b) v_{ab}` at `ω₀`. -/
def RegularizedTruncatedInnerProductBasicStatement : Prop :=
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
  ∀ (SP : Finset (characterLattice T)), SP ⊆ simpleFinset ν hG hi →
  ∀ Tp : V T,
  (∀ (φ ψ : AdelicGroupPoints F G → ℂ),
    𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SP) φ →
    𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SP) ψ →
    let E : Set (V T →ₗ[ℝ] ℂ) :=
      {ω₀ | ∃ v, HasRegularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SP Tp φ ψ ω₀ v}
    (∀ (ω₀ : V T →ₗ[ℝ] ℂ) (v : ℂ),
      HasRegularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SP Tp φ ψ ω₀ v →
        regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SP Tp φ ψ ω₀ = v) ∧
    (∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] (V T →ₗ[ℝ] ℂ)), IsOpen (e ⁻¹' E)) ∧
    Langlands.Analysis.Meromorphic.IsHolomorphicInCoordinatesOn
      (fun ω => regularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SP Tp φ ψ ω) E ∧
    ∀ (ω₀ : V T →ₗ[ℝ] ℂ) (W : Set (V T →ₗ[ℝ] ℂ)),
      (∃ (ω₁ : V T →ₗ[ℝ] ℂ) (v₁ : ℂ),
        HasRegularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SP Tp φ ψ ω₁ v₁) →
      (∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] (V T →ₗ[ℝ] ℂ)), IsOpen (e ⁻¹' W)) → ω₀ ∈ W →
      (∀ ω ∈ W, IsTwistedTruncatedInnerProductConvergent hG hi D hK₀ hρ μ₁ SP Tp φ ψ ω) →
        HasRegularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SP Tp φ ψ ω₀
          (twistedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SP Tp φ ψ ω₀)) ∧
  ((∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) →
  ∀ (m m' : ℕ) (φs : Fin m → AdelicGroupPoints F G → ℂ)
    (ψs : Fin m' → AdelicGroupPoints F G → ℂ),
    (∀ a, 𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SP) (φs a)) →
    (∀ b, 𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SP) (ψs b)) →
  ∀ (c : Fin m → ℂ) (c' : Fin m' → ℂ) (ω₀ : V T →ₗ[ℝ] ℂ) (v : Fin m → Fin m' → ℂ),
    (∀ a b, HasRegularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SP Tp (φs a) (ψs b) ω₀
      (v a b)) →
    HasRegularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SP Tp
      (fun x => ∑ a, c a * φs a x) (fun x => ∑ b, c' b * ψs b x) ω₀
      (∑ a, ∑ b, c a * (starRingEnd ℂ) (c' b) * v a b))

end Langlands.Global
