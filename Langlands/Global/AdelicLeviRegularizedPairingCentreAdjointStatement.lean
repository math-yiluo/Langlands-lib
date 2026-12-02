import Langlands.Global.AdelicLeviRegularizedTruncatedInnerProduct
import Langlands.Global.AdelicRelativeTruncatedInnerProductPolyExpStatement
import Langlands.Global.AdelicNormOneEnvelopingAdjoint

/-! # The centre of the Levi enveloping algebra is adjoint for the regularized Levi integral

The pairing is Lapid's regularized Levi integral (2011, §5.2, p. 320 and §7, p. 324). The
condition on constant-term exponents comes from Jacquet–Lapid–Rogawski (1999, §12, p. 207),
with the second exponent conjugated. The infinitesimal assertion corresponds to right-translation
equivariance for the diagonal regularized period (Zydor, arXiv:1903.01697v2, Theorem 4.1(4), p. 33).

The element `z` acts on a function `φ` on `G(𝔸)` through the Levi: `(z φ)(g)` is the value at
`1` of the derivative by `z` of the function `m ↦ φ(m g)` on `M_Q(F_∞)`. On the restrictions
`m ↦ φ(m k)` this is the right derivative by `z`, since `z` is invariant under conjugation.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces InfiniteAdelicGroupPoints

/-- The centre of the enveloping algebra of `M_Q(F_∞)` is adjoint for the value at `ω = 0`
of the regularized Levi integral on the regular exponent domain.

With the ambient group and truncation data fixed there is a uniform threshold `c₀`.
Let `Q` be the standard parabolic with `Δ_0^Q = S.roots`,
`μ_M` a Haar measure on `M_Q(𝔸)`, `e` coordinates on the real character space of `Q`, `β`
a continuous compactly supported weight, `x, x' ∈ X^*(Q) ⊗ ℂ` with
`x + x̄' = 0`, and `T` with `c₀ < α(T)` for every simple relative root `α`. Let `M_Q` carry a
smooth structure `hsM`, `z` be central in the complexified enveloping algebra of `M_Q(F_∞)` and
`z*` its Hermitian adjoint (`adelicCenterAdjoint`). Let `φ, ψ` be automorphic forms on
`Q(F) U_Q(𝔸) \ G(𝔸)` with `A_Q`-central exponents `x`, `x'`. Supply finite constant-term
decompositions for `φ, ψ` at each standard `R ⊆ Q` by polynomial orbits. For every pair of
labels at `R`, the sum after conjugating the second and subtracting `2ρ_R` is nonzero
on each edge of the chamber in `𝔞_R^Q`, as in `relativeTruncatedInnerProductExponent`.
Let `φ' = z φ`, `ψ' = z* ψ` through the Levi. For every `g ∈ G(𝔸)`, the function
`m ↦ φ(m g)` on `M_Q(F_∞)` is smooth and `φ'(g)` is the value at `1` of its derivative by
`z`, and likewise for `ψ`, `ψ'`, `z*`. If
`v` is a value at `ω = 0` of the meromorphic continuation of the Levi integral of `(φ', ψ)` and
`v'` one of `(φ, ψ')` (`HasRegularizedLeviTruncatedInnerProduct`), then `v = v'`. -/
def LeviRegularizedPairingCentreAdjointStatement : Prop :=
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
  ∀ (x x' : ComplexCharacterParameter F (Standard.parabolicScheme i ν S.roots)),
    x + parameterConj F _ x' = 0 →
  ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) →
  ∀ [IsAffine (Standard.leviScheme i ν S.roots).X.left] {dM : ℕ}
    (hsM : SmoothOfRelativeDimension dM (Standard.leviScheme i ν S.roots).X.hom)
    (hcalcM : AdelicDifferentialCommutator F (Standard.leviScheme i ν S.roots) hsM)
    (z : AdelicEnvelopingCenter F (Standard.leviScheme i ν S.roots) hsM),
  let lev : AdelicGroupPoints F (Standard.leviScheme i ν S.roots) → AdelicGroupPoints F G :=
    fun m => map F _ G (Standard.parabolicHom i ν S.roots)
      (map F _ _ (Standard.leviToParabolic i ν S.roots) m)
  ∀ (φ ψ φ' ψ' : AdelicGroupPoints F G → ℂ),
    𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex S.1) φ →
    𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex S.1) ψ →
    (∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F (Standard.leviScheme i ν S.roots),
      ∀ g : AdelicGroupPoints F G,
        φ (lev a * g) =
          parameterPower F _ x (map F _ _ (Standard.leviToParabolic i ν S.roots) a) * φ g) →
    (∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F (Standard.leviScheme i ν S.roots),
      ∀ g : AdelicGroupPoints F G,
        ψ (lev a * g) =
          parameterPower F _ x' (map F _ _ (Standard.leviToParabolic i ν S.roots) a) * ψ g) →
  let J := 𝓕.finsetIndex S.1
  ∀ (k k' : StandardIndex F G i ν → ℕ) (b : ℕ)
    (lam : ∀ R, Fin (k R) → ComplexCharacterParameter F (𝓕.P R))
    (lam' : ∀ R, Fin (k' R) → ComplexCharacterParameter F (𝓕.P R))
    (f : ∀ R, Fin (k R) → AdelicGroupPoints F G → ℂ)
    (f' : ∀ R, Fin (k' R) → AdelicGroupPoints F G → ℂ),
    (∀ R, R ≤ J → ∀ j, 𝓕.HasPolynomialOrbit R (lam R j) b (f R j)) →
    (∀ R, R ≤ J → ∀ j, 𝓕.HasPolynomialOrbit R (lam' R j) b (f' R j)) →
    (∀ R, R ≤ J → 𝓕.constantTerm R φ = ∑ j, f R j) →
    (∀ R, R ≤ J → 𝓕.constantTerm R ψ = ∑ j, f' R j) →
    (∀ R, R ≤ J → ∀ (j : Fin (k R)) (j' : Fin (k' R)) (α : characterLattice T),
      α ∈ S.1 → α ∉ R.1 → ∀ H : V T,
        (∀ root ∈ R.1, eval T root H = 0) →
        ArthurRelative.levelProjection hG hi ν D (S.1 : Set (characterLattice T)) H = 0 →
        (∀ root ∈ S.1, root ∉ R.1 → eval T root H = if root = α then 1 else 0) →
        relativeTruncatedInnerProductExponent F i ν hG hi hν D (S.1 : Set (characterLattice T))
          R (lam R j) (lam' R j') H ≠ 0) →
    (∀ g : AdelicGroupPoints F G,
      ∃ h : (fun m => φ (lev (ofInfinite F _ m) * g)) ∈
          InfinitePlotSmoothFunctions F (Standard.leviScheme i ν S.roots),
        φ' g = (plotSmoothEnvelopingAction F _ hsM hcalcM z.val ⟨_, h⟩).val 1) →
    (∀ g : AdelicGroupPoints F G,
      ∃ h : (fun m => ψ (lev (ofInfinite F _ m) * g)) ∈
          InfinitePlotSmoothFunctions F (Standard.leviScheme i ν S.roots),
        ψ' g = (plotSmoothEnvelopingAction F _ hsM hcalcM (adelicCenterAdjoint hsM z).val
          ⟨_, h⟩).val 1) →
  ∀ v v' : ℂ,
    HasRegularizedLeviTruncatedInnerProduct hG hi D hK₀ hρ S.1 μM Tp e β x x' φ' ψ 0 v →
    HasRegularizedLeviTruncatedInnerProduct hG hi D hK₀ hρ S.1 μM Tp e β x x' φ ψ' 0 v' →
    v = v'

end Langlands.Global
