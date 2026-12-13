import Langlands.Representation.RealReductive.ConstantTerm
import Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement
import Langlands.Representation.RealReductive.CartanFullLeviRoots

/-!
# The reduction of the invariant integral to the Levi factor

Harish-Chandra's formula expressing the invariant integral `F_f^H` of a θ-stable Cartan
subgroup `H = TA` of `⁰G` through the invariant integral, on the compact Cartan subgroup `T` of
`M`, of the constant term of the average of `f` over `K`-conjugation (Wallach 1988, 7.4.8 (2),
Lemma 7.4.9 and 7.4.10, printed pp. 248–250; Knapp 1986, Lemma 10.17, printed p. 351), with
the factor `ζ` of the design note `notes/representation/real-reductive-groups-design.md`
(route of S14.3).
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup

universe u v

/-- **The reduction of the invariant integral to the Levi factor** (Wallach 1988, 7.4.8 (2),
Lemma 7.4.9 and 7.4.10 (1)–(2), printed pp. 248–250, with the factor `ζ`; Knapp 1986,
Lemma 10.17, printed p. 351). Let `𝔥` be a θ-stable Cartan subalgebra and `P = MAN` a
parabolic pair whose split component `𝔞` is `𝔥 ∩ 𝔭`, let `Φ` be a positive system of the roots
of `𝔥` adapted to `P` (every positive root that is not imaginary has positive real part at the
regular element `H₀ ∈ 𝔞` of `P`, so that the roots of `𝔫` are the positive nonimaginary
roots), and let `B = P.leviCartan 𝔥` and `S = P.fullLeviPositiveSystem Φ` be the Cartan
subalgebra and the positive system (the positive imaginary roots) of the Levi group
`L = P.leviGroup`. Fix compatible measures for `H\⁰G` and `T\⁰L`, `T = L.cartanSubgroup B`,
and a Haar measure `dN` of `N`. Then there is `c > 0` such that for every continuous function
`f` on `⁰G` and every regular `x = (h, z)` in the ρ-cover of `H` with an integrable orbit
function on `H\⁰G`, the decomposition `h = t exp Y` with `t ∈ T` and `Y ∈ 𝔞 ∩ ⁰𝔤` gives an
integrable Levi orbit function at `t` for `u_Y`. For every `w` with `(t, w)` in the ρ-cover
of `T`,

`F_f^H(h, z) = c · (z e^{−ρ(Y)} / w) · F_{u_Y}^T(t, w)`,

where `u_Y(m) = (f̄)^P(m exp Y)` on `⁰L` is the slice of the constant term of the
`K`-conjugation average `f̄` of `f`, `ρ = P.rho`, and `F^T` is the invariant integral of `L`. -/
def InvariantIntegralLeviReductionStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
    ∀ P : ParabolicPair R,
      P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype →
    ∀ Φ : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 Φ →
      (∀ α ∈ Φ, ¬ R.IsImaginaryCartanRoot 𝔥 α → ∀ H₀ : 𝔥,
        ((H₀ : R.lieAlgebra) : 𝔸) = ((P.regularElement : P.splitPart) : 𝔸) → 0 < (α H₀).re) →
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
      ∀ x ∈ R.rhoCoverRegularSet 𝔥 Φ,
        Integrable (centralizingOrbitFunction (R.cartanSubgroup 𝔥)
          (((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.cartanSubgroup 𝔥) : R.zeroGroup) f) ν →
      ∀ (t : P.leviGroup.cartanSubgroup (P.leviCartan 𝔥)) (Y : P.splitZeroPart),
        ((P.leviZeroToSlice (t : P.leviGroup.zeroGroup) * P.splitZeroExp Y : P.leviSlice) :
            R.zeroGroup) = (((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.cartanSubgroup 𝔥) :
              R.zeroGroup) →
      let u_Y := fun m : P.leviGroup.zeroGroup =>
        P.constantTerm μN (R.conjugationAverage f) (P.leviZeroToSlice m * P.splitZeroExp Y)
      Integrable (centralizingOrbitFunction (P.leviGroup.cartanSubgroup (P.leviCartan 𝔥))
        (t : P.leviGroup.zeroGroup) u_Y) νL ∧
        ∀ (w : ℂˣ) (hw : (t, w) ∈ P.leviGroup.rhoCover (P.leviCartan 𝔥)
            (P.fullLeviPositiveSystem Φ)),
          R.invariantIntegral 𝔥 Φ ν f x =
            (c : ℂ) * (((x : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂ) *
                (Real.exp (-P.rho (Y : P.splitPart)) : ℂ) / (w : ℂ)) *
              P.leviGroup.invariantIntegral (P.leviCartan 𝔥) (P.fullLeviPositiveSystem Φ) νL
                u_Y ⟨(t, w), hw⟩

end Langlands.RealReductive

end
