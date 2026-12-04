import Langlands.Global.AdelicLeviRegularizedTruncatedInnerProduct
import Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement

/-! # Convergence of the Levi integral of square-integrable forms near `ω = 0`

Lapid 2011, §5.2 (p.320): if `φ` and `ψ` are square-integrable automorphic forms on `M_Q`, the
Levi integral `∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk` converges absolutely for `ω` in a
neighbourhood of `0`. The reason is the sign of the exponents of the constant terms along every
`R ⊊ Q`. Lapid normalizes exponents by the half modulus (§2, (1), p.311): an exponent `λ` of the
ordinary action of the split component `A_R` is `λ = μ + ρ_R` with a normalized exponent `μ`. For
square-integrable forms every normalized exponent satisfies `Re μ = ∑_{α ∈ Δ_R^Q} c_α α` with all
`c_α < 0` (Mœglin–Waldspurger I.4.11, pp.74–77, as used in the proof of Lemma 6, Lapid 2011, §6,
p.322). The proposition
`LeviTwistedTruncatedInnerProductSquareIntegrableConvergenceStatement` states this for forms
`φ`, `ψ ∈ A^2_Q` with the `A_Q`-central exponents `x = x' = ρ_Q`, for `T` beyond a threshold:
there is a set `W ∋ 0`, open in every system of linear coordinates of `𝔞_{0,ℂ}^*`, on which all
integrands of the Levi integral are integrable (`IsLeviTwistedTruncatedInnerProductConvergent`). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces

/-- **Lapid 2011, §5.2: the Levi integral of square-integrable forms converges near
`ω = 0`.**

For every number field `F`, connected reductive `G`, maximal split torus `i`, generic cocharacter
`ν`, reflection data `D`, comparison `hρ`, subgroup `K` of `G(𝔸)` with the four conditions of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`, closed matrix embedding `rho`, smooth
structure `hsmooth` and commutator datum `hcalc` (`AdelicDifferentialCommutator`), there is a
threshold `c₀` with the following property. For every standard parabolic subgroup `Q` (indexed
by `S`, `Δ_0^Q = S.roots`), Haar measure `μ_M` on `M_Q(𝔸)`, linear isomorphism
`e : ℝⁿ ≃ X^*(Q) ⊗ ℝ`, continuous compactly supported weight `β` on `ℝⁿ`, forms `φ`, `ψ ∈ A^2_Q`
(`IsSquareIntegrableInducedForm`) and `T ∈ 𝔞_0` with `c₀ < α(T)` for all simple relative roots
`α`, there is a set `W` of `ω ∈ 𝔞_{0,ℂ}^*` containing `0`, open in every system of linear
coordinates, such that the Levi integral of `φ`, `ψ` with the `A_Q`-central exponents
`x = x' = ρ_Q` (`halfModulusParameter`) converges absolutely at every `ω ∈ W`
(`IsLeviTwistedTruncatedInnerProductConvergent`). -/
def LeviTwistedTruncatedInnerProductSquareIntegrableConvergenceStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i),
    IsGenericCocharacter i ν →
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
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
  ∃ c₀ : ℝ,
  ∀ (S : ArthurTruncation.StandardIndex hG hi ν)
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν S.roots))), μM.IsHaarMeasure →
  ∀ (n : ℕ) (e : (Fin n → ℝ) ≃ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν S.roots))
    (β : (Fin n → ℝ) → ℝ), Continuous β → HasCompactSupport β →
  ∀ (φ ψ : AdelicGroupPoints F G → ℂ),
    IsSquareIntegrableInducedForm K (hK S).isCompact rho hsmooth hcalc
      (Standard.parabolicHom i ν S.roots) (Standard.unipotentToParabolic i ν S.roots)
      (Standard.leviToParabolic i ν S.roots) φ →
    IsSquareIntegrableInducedForm K (hK S).isCompact rho hsmooth hcalc
      (Standard.parabolicHom i ν S.roots) (Standard.unipotentToParabolic i ν S.roots)
      (Standard.leviToParabolic i ν S.roots) ψ →
  ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) →
  ∃ W : Set (V T →ₗ[ℝ] ℂ),
    (∀ (m : ℕ) (c : (Fin m → ℂ) ≃ₗ[ℂ] (V T →ₗ[ℝ] ℂ)), IsOpen (c ⁻¹' W)) ∧
    (0 : V T →ₗ[ℝ] ℂ) ∈ W ∧
    ∀ ω ∈ W, IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK₀ hρ S.1 μM Tp e β
      (halfModulusParameter F _) (halfModulusParameter F _) φ ψ ω

end Langlands.Global
