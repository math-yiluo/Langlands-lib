import Langlands.Global.AdelicLeviRegularizedTruncatedInnerProduct
import Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement
import Langlands.Global.AdelicStandardParabolicFamilyConstruction
import Langlands.Global.AdelicHarishChandraDecomposition

/-! # Common convergence of the twisted Levi integrals of truncated automorphic forms

Lapid 2011, §5.2 (p.320), gives a convergence criterion for the norm-one twisted integral and
uses the `K`-average on the norm-one Levi in §7 (p.324). Its convergence region for each pair
contains a translate of a fixed cone. Finitely many such translates have a nonempty open
intersection. `LeviTwistedTruncatedInnerProductCommonConvergenceStatement` concerns the
corresponding weighted integral `leviTwistedTruncatedInnerProduct` on the full adelic Levi.
It asks for a common open set of absolute convergence for finitely many pairs of forms,
for truncation parameters `T` beyond a threshold `c₀` chosen before the forms.

A common convergence set is what is needed to compare the meromorphic continuations attached to
different pairs of forms, for example for the sesquilinearity of the regularized values
(clause 4 of `LeviRegularizedTruncatedInnerProductBasicStatement`). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces

/-- **Common convergence of the weighted `ω`-twisted Levi integrals for finitely many pairs
of forms.** The norm-one source is Lapid 2011, §5.2 (p.320) and §7 (p.324), after
Jacquet–Lapid–Rogawski 1999, §12 (pp.207–208).

For every number field `F`, connected reductive `G`, maximal split torus `i`, generic cocharacter
`ν` (with the canonical standard parabolic family `𝓕`), reflection data `D`, comparison `hρ`,
subgroup `K` of `G(𝔸)` with the four conditions of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`, closed matrix embedding `rho` and
smooth structure `hsmooth`, there is a threshold `c₀` such that for every standard parabolic `Q`
(with `Δ_0^Q = S`), Haar measure `μM` on `M_Q(𝔸)`, linear coordinates `e` on `𝔞_Q`, continuous
compactly supported weight `β`, parameters `x`, `x'` and truncation parameter `T ∈ 𝔞_0` with
`c₀ < α(T)` for all simple relative roots `α`: for finite families `φ_a`, `ψ_b` of automorphic
forms on `Q(F) U_Q(𝔸) \ G(𝔸)` (for `rho` and `K_∞ = K ∩ G(F_∞)`) there is a nonempty set `W` of
parameters `ω ∈ 𝔞_{0,ℂ}^* = Hom_ℝ(𝔞_0, ℂ)`, open in every complex linear coordinate system, such
that for every `ω ∈ W` and all `a`, `b` the integrals defining `leviTwistedTruncatedInnerProduct`
for `φ_a`, `ψ_b` converge absolutely (`IsLeviTwistedTruncatedInnerProductConvergent`). -/
def LeviTwistedTruncatedInnerProductCommonConvergenceStatement : Prop :=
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
    (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) →
  ∀ (m m' : ℕ) (φs : Fin m → AdelicGroupPoints F G → ℂ)
    (ψs : Fin m' → AdelicGroupPoints F G → ℂ),
    (∀ a, 𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex S.1) (φs a)) →
    (∀ b, 𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex S.1) (ψs b)) →
  ∃ W : Set (V T →ₗ[ℝ] ℂ),
    (∀ (k : ℕ) (c : (Fin k → ℂ) ≃ₗ[ℂ] (V T →ₗ[ℝ] ℂ)), IsOpen (c ⁻¹' W)) ∧ W.Nonempty ∧
    ∀ ω ∈ W, ∀ a b,
      IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK₀ hρ S.1 μM Tp e β x x'
        (φs a) (ψs b) ω

end Langlands.Global
