import Langlands.Global.AdelicLeviRegularizedTruncatedInnerProduct
import Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement
import Langlands.Global.AdelicStandardParabolicFamilyConstruction
import Langlands.Global.AdelicHarishChandraDecomposition

/-! # Basic properties of the regularized Levi integral of truncated automorphic forms

Lapid 2011, §5.2 (p.320) and §7 (p.324), after Jacquet–Lapid–Rogawski 1999, for the Levi
component `M_Q` of a standard parabolic subgroup `Q`: Lapid states, for automorphic forms and
`T` sufficiently regular in the positive chamber, that the `ω`-twisted integral
`∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk` (`leviTwistedTruncatedInnerProduct`) converges for
`Re ω` in a suitable cone and has a meromorphic continuation in `ω`, whose values are taken at
points where it is holomorphic. The proposition
`LeviRegularizedTruncatedInnerProductBasicStatement` records the following properties of the
regularized value `regularizedLeviTruncatedInnerProduct` for `φ`, `ψ ∈ 𝒜_Q`:

* the value of the continuation at a point is unique;
* the set of points where a value exists is open, and the regularized value is holomorphic there;
* once the continuation exists, it has the value of the integral wherever the integrals converge
  on an open set;
* the regularized value is sesquilinear in finite linear combinations of forms, for truncation
  parameters `T` beyond a threshold `c₀` fixed before `Q`, `μ_M`, `e`, `β`, `x`, `x'`, `T` and
  the forms. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces

/-- **Lapid 2011, §5.2 (p.320) and §7 (p.324); Jacquet–Lapid–Rogawski 1999: basic properties of
the regularized Levi integral `∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk`.**

For every number field `F`, connected reductive `G`, maximal split torus `i`, generic cocharacter
`ν` (with the canonical standard parabolic family `𝓕`), reflection data `D`, comparison `hρ`,
subgroup `K` of `G(𝔸)` with the four conditions of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`, closed matrix embedding `rho`,
and smooth structure `hsmooth`, there is a threshold `c₀` such that for every standard
parabolic `Q` (indexed by `S`, `Δ_0^Q = S.roots`), Haar measure `μ_M` on `M_Q(𝔸)`, linear
isomorphism `e : ℝⁿ ≃ X^*(Q) ⊗ ℝ`, continuous compactly supported weight `β` on `ℝⁿ`, parameters
`x`, `x' ∈ X^*(Q) ⊗ ℂ` and truncation parameter `T ∈ 𝔞_0` the following hold, where `𝒜_Q`
denotes the automorphic forms on `Q(F) U_Q(𝔸) \ G(𝔸)` for `rho` and `K_∞ = K ∩ G(F_∞)`, and
"open" for a subset of `𝔞_{0,ℂ}^* = Hom_ℝ(𝔞_0, ℂ)` means open in every complex linear coordinate
system.

1. For `φ`, `ψ ∈ 𝒜_Q`, whenever `v` is a value at `ω₀` of the meromorphic continuation
   (`HasRegularizedLeviTruncatedInnerProduct`), it is the regularized value
   `regularizedLeviTruncatedInnerProduct` at `ω₀`.
2. For `φ`, `ψ ∈ 𝒜_Q`, the set `E` of the points `ω₀` at which a value exists is open, and the
   regularized value is holomorphic on `E` in linear coordinates.
3. For `φ`, `ψ ∈ 𝒜_Q` such that the continuation has a value at some point, if the integrals
   defining the Levi integral converge absolutely at every point of an open set `W ∋ ω₀`, then
   the value of the integral at `ω₀` is a value of the continuation at `ω₀`.
4. If `c₀ < α(T)` for every simple relative root `α`: for finite families `φ_a`, `ψ_b` in `𝒜_Q`
   and scalars `c_a`, `d_b`, if every pair `φ_a`, `ψ_b` has the value `v_{ab}` at `ω₀`, then
   `∑_a c_a φ_a`, `∑_b d_b ψ_b` have the value `∑_{a,b} c_a conj(d_b) v_{ab}` at `ω₀`. -/
def LeviRegularizedTruncatedInnerProductBasicStatement : Prop :=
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
  ∀ (S : ArthurTruncation.StandardIndex hG hi ν)
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν S.roots))), μM.IsHaarMeasure →
  ∀ (n : ℕ) (e : (Fin n → ℝ) ≃ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν S.roots))
    (β : (Fin n → ℝ) → ℝ), Continuous β → HasCompactSupport β →
  ∀ (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν S.roots)) (Tp : V T),
  (∀ (φ ψ : AdelicGroupPoints F G → ℂ),
    𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex S.1) φ →
    𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex S.1) ψ →
    let E : Set (V T →ₗ[ℝ] ℂ) :=
      {ω₀ | ∃ v, HasRegularizedLeviTruncatedInnerProduct hG hi D hK₀ hρ S.1 μM Tp e β x x' φ ψ
        ω₀ v}
    (∀ (ω₀ : V T →ₗ[ℝ] ℂ) (v : ℂ),
      HasRegularizedLeviTruncatedInnerProduct hG hi D hK₀ hρ S.1 μM Tp e β x x' φ ψ ω₀ v →
        regularizedLeviTruncatedInnerProduct hG hi D hK₀ hρ S.1 μM Tp e β x x' φ ψ ω₀ = v) ∧
    (∀ (m : ℕ) (c : (Fin m → ℂ) ≃ₗ[ℂ] (V T →ₗ[ℝ] ℂ)), IsOpen (c ⁻¹' E)) ∧
    Langlands.Analysis.Meromorphic.IsHolomorphicInCoordinatesOn
      (fun ω => regularizedLeviTruncatedInnerProduct hG hi D hK₀ hρ S.1 μM Tp e β x x' φ ψ ω)
      E ∧
    ∀ (ω₀ : V T →ₗ[ℝ] ℂ) (W : Set (V T →ₗ[ℝ] ℂ)),
      (∃ (ω₁ : V T →ₗ[ℝ] ℂ) (v₁ : ℂ),
        HasRegularizedLeviTruncatedInnerProduct hG hi D hK₀ hρ S.1 μM Tp e β x x' φ ψ ω₁ v₁) →
      (∀ (m : ℕ) (c : (Fin m → ℂ) ≃ₗ[ℂ] (V T →ₗ[ℝ] ℂ)), IsOpen (c ⁻¹' W)) → ω₀ ∈ W →
      (∀ ω ∈ W, IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK₀ hρ S.1 μM Tp e β x x'
        φ ψ ω) →
        HasRegularizedLeviTruncatedInnerProduct hG hi D hK₀ hρ S.1 μM Tp e β x x' φ ψ ω₀
          (leviTwistedTruncatedInnerProduct hG hi D hK₀ hρ S.1 μM Tp e β x x' φ ψ ω₀)) ∧
  ((∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) →
  ∀ (m m' : ℕ) (φs : Fin m → AdelicGroupPoints F G → ℂ)
    (ψs : Fin m' → AdelicGroupPoints F G → ℂ),
    (∀ a, 𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex S.1) (φs a)) →
    (∀ b, 𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex S.1) (ψs b)) →
  ∀ (c : Fin m → ℂ) (c' : Fin m' → ℂ) (ω₀ : V T →ₗ[ℝ] ℂ) (v : Fin m → Fin m' → ℂ),
    (∀ a b, HasRegularizedLeviTruncatedInnerProduct hG hi D hK₀ hρ S.1 μM Tp e β x x' (φs a)
      (ψs b) ω₀ (v a b)) →
    HasRegularizedLeviTruncatedInnerProduct hG hi D hK₀ hρ S.1 μM Tp e β x x'
      (fun g => ∑ a, c a * φs a g) (fun g => ∑ b, c' b * ψs b g) ω₀
      (∑ a, ∑ b, c a * (starRingEnd ℂ) (c' b) * v a b))

end Langlands.Global
