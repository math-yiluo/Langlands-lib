import Langlands.Representation.RealReductive.ConstantTerm
import Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement
import Langlands.Representation.RealReductive.ParabolicNilradicalLangHaar
import Langlands.Representation.RealReductive.ParabolicLeviSliceCoordinates
import Langlands.Representation.RealReductive.CartanFullLevi

/-!
# The reduction of orbital integrals to the Levi factor, in `[0, ∞]`

The form in `[0, ∞]` of the reduction of the orbital integral over `H\⁰G`, for a θ-stable
Cartan subgroup `H = TA`, to iterated integrals over `T\⁰L`, the nilradical `N` and `K`
(Wallach 1988, 7.4.8 (2), Lemma 7.4.9 and 7.4.10 (1), printed pp. 248–250; Knapp 1986,
Lemma 10.16, printed p. 351, for nonnegative functions).
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup

universe u v

/-- **The reduction of orbital integrals to the Levi factor, in `[0, ∞]`** (Wallach 1988,
7.4.8 (2), Lemma 7.4.9 and 7.4.10 (1), printed pp. 248–250; Knapp 1986, Lemma 10.16, printed
p. 351). Let `𝔥` be a θ-stable Cartan subalgebra, `P = MAN` a parabolic pair whose split
component `𝔞` is `𝔥 ∩ 𝔭`, `Φ` a positive system of the roots of `𝔥`, `L = P.leviGroup` and
`T` the Cartan subgroup of `⁰L` for `P.leviCartan 𝔥`. Fix compatible measures `ν` for `H\⁰G`
and `νL` for `T\⁰L`, and a Haar measure `dn` of `N`; `dk` is the normalized Haar measure of
`K`. Then there is `c > 0` such that for every continuous `f` on `⁰G`, every `h ∈ H` with
`ξ_α(h) ≠ 1` for all `α ∈ Φ` and every decomposition `h = t exp Y` with `t ∈ T` and
`Y ∈ 𝔞 ∩ ⁰𝔤`,

`∫_{H\⁰G} |f(y⁻¹ h y)| dy = (c / |det(Ad(h) - 1)|_𝔫|) ·
  ∫_{T\⁰L} ∫_N ∫_K |f(k n m⁻¹ t m exp Y k⁻¹)| dk dn dm`

in `[0, ∞]`, where the integrands are the orbit functions `centralizingOrbitFunction` of `H`
at `h` and of `T` at `t` (zero when the subgroup does not centralize the point), and
`|det(Ad(h) - 1)|_𝔫|` is `P.nilradicalLangJacobian` at `h⁻¹`. -/
def InvariantIntegralLeviReductionNormStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
    ∀ P : ParabolicPair R,
      P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype →
    ∀ Φ : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 Φ →
    ∀ (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
      (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
      (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))),
      IsCompatible (R.cartanSubgroup 𝔥) μ μH ν →
    ∀ (μL : Measure P.leviGroup.zeroGroup) [μL.IsHaarMeasure]
      (μT : Measure (P.leviGroup.cartanSubgroup (P.leviCartan 𝔥))) [μT.IsHaarMeasure]
      [IsMulRightInvariant μT]
      (νL : Measure (LeftQuotient (P.leviGroup.cartanSubgroup (P.leviCartan 𝔥)))),
      IsCompatible (P.leviGroup.cartanSubgroup (P.leviCartan 𝔥)) μL μT νL →
    ∀ [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
      (μN : Measure P.nilradicalSubgroup) [μN.IsHaarMeasure],
    ∃ c : ℝ, 0 < c ∧
      ∀ f : R.zeroGroup → ℂ, Continuous f →
      ∀ h : R.cartanSubgroup 𝔥, (∀ α ∈ Φ, ((R.cartanRootCharacter 𝔥 α h : ℂˣ) : ℂ) ≠ 1) →
      ∀ (t : P.leviGroup.cartanSubgroup (P.leviCartan 𝔥)) (Y : P.splitZeroPart),
        ((P.leviZeroToSlice (t : P.leviGroup.zeroGroup) * P.splitZeroExp Y : P.leviSlice) :
            R.zeroGroup) = (h : R.zeroGroup) →
        ∫⁻ q, ‖centralizingOrbitFunction (R.cartanSubgroup 𝔥) (h : R.zeroGroup) f q‖ₑ ∂ν =
          ENNReal.ofReal (c / P.nilradicalLangJacobian
              (P.leviSliceToLevi
                (P.leviZeroToSlice (t : P.leviGroup.zeroGroup) * P.splitZeroExp Y))⁻¹) *
            ∫⁻ q, ∫⁻ n, ∫⁻ k,
              ‖centralizingOrbitFunction (P.leviGroup.cartanSubgroup (P.leviCartan 𝔥))
                  (t : P.leviGroup.zeroGroup)
                  (fun m : P.leviGroup.zeroGroup =>
                    f (Subgroup.inclusion R.maximalCompact_le_zeroGroup k *
                      (⟨(n : G), P.nilradicalSubgroup_le_zeroGroup n.2⟩ *
                        ((P.leviZeroToSlice m * P.splitZeroExp Y : P.leviSlice) :
                          R.zeroGroup)) *
                      (Subgroup.inclusion R.maximalCompact_le_zeroGroup k)⁻¹)) q‖ₑ
              ∂R.maximalCompactHaar ∂μN ∂νL

end Langlands.RealReductive

end
