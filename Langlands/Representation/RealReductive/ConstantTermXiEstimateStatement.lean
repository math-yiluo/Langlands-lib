import Langlands.Representation.RealReductive.ConstantTerm
import Langlands.Representation.RealReductive.LeviGroup
import Langlands.Representation.RealReductive.SphericalFunction

/-!
# Harish-Chandra's estimate of the spherical function along the nilradical

Harish-Chandra's majorant for the constant term of a Schwartz function (Harish-Chandra 1975,
§10, Lemma 2, printed p. 130; Wallach 1988, proof of 7.2.1, printed pp. 231–233): for a
parabolic pair `P = MAN`, the integral over `N` of the spherical function `Ξ` of `G`, weighted by
a sufficiently high power of `(1 + σ)⁻¹`, is bounded on `n m exp Y` by `e^{ρ(Y)}` times the
spherical function of the Levi group at `m`, with arbitrary polynomial decay in `m` and in `Y`.
The points `m exp Y`, `m ∈ ⁰L = M` and `Y ∈ 𝔞₀ = 𝔞 ∩ ⁰𝔤`, are those of the Levi slice
`MA ∩ ⁰G` on which the constant term `ParabolicPair.constantTerm` is evaluated.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

/-- **Harish-Chandra's estimate of `Ξ` along the nilradical** (Harish-Chandra 1975, §10,
Lemma 2, printed p. 130, with Lemma 1 (6) there; Wallach 1988, proof of 7.2.1, printed
pp. 231–233). Let `P = MAN` be a parabolic pair of `R` with Levi group `L = MA = P.leviGroup`,
`⁰L = M`, nilradical `N` with a Haar measure `dn`, and `𝔞₀ = 𝔞 ∩ ⁰𝔤`
(`ParabolicPair.splitZeroPart`). Let `Ξ = sphericalXi d` and `σ = R.cartanLength` on `G`, and
`Ξ_L = sphericalXi dL` and `σ_L = P.leviGroup.cartanLength` on `L`, for Iwasawa coordinates `d`
of `G` and `dL` of `L`. For every `r ≥ 0` there are `s` and `C` such that for all `m ∈ ⁰L` and
`Y ∈ 𝔞₀`, with `x = m exp Y`, the function `n ↦ Ξ(n x) (1 + σ(n x))^{-s}` is integrable on `N`
and

`e^{-ρ(Y)} ∫_N Ξ(n x) (1 + σ(n x))^{-s} dn ≤ C Ξ_L(m) (1 + σ_L(m))^{-r} (1 + σ(exp Y))^{-r}`. -/
def ConstantTermXiEstimateStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (d : R.IwasawaCoordinates) (dL : P.leviGroup.IwasawaCoordinates)
    [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
    (μN : Measure P.nilradicalSubgroup) [μN.IsHaarMeasure],
    ∀ r : ℝ, 0 ≤ r → ∃ s C : ℝ, ∀ (m : P.leviGroup.zeroGroup) (Y : P.splitZeroPart),
      Integrable (fun n : P.nilradicalSubgroup =>
        sphericalXi d ((n : G) * ((m : P.leviSubgroup) : G) * ((P.splitZeroExp Y : R.zeroGroup) : G)) *
          (1 + R.cartanLength
            ((n : G) * ((m : P.leviSubgroup) : G) * ((P.splitZeroExp Y : R.zeroGroup) : G))) ^ (-s))
        μN ∧
      Real.exp (-P.rho (Y : P.splitPart)) *
          ∫ n : P.nilradicalSubgroup,
            sphericalXi d ((n : G) * ((m : P.leviSubgroup) : G) * ((P.splitZeroExp Y : R.zeroGroup) : G)) *
              (1 + R.cartanLength
                ((n : G) * ((m : P.leviSubgroup) : G) * ((P.splitZeroExp Y : R.zeroGroup) : G))) ^ (-s)
            ∂μN ≤
        C * sphericalXi dL (m : P.leviSubgroup) *
          (1 + P.leviGroup.cartanLength (m : P.leviSubgroup)) ^ (-r) *
            (1 + R.cartanLength ((P.splitZeroExp Y : R.zeroGroup) : G)) ^ (-r)

end Langlands.RealReductive

end
