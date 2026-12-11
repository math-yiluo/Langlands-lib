import Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement
import Langlands.Representation.RealReductive.CompactCartanRootPlane

/-!
# Harish-Chandra's jump relation at a noncompact imaginary root

Let `𝔥` be a θ-stable Cartan subalgebra and `α` a noncompact imaginary root of `𝔥`. The
invariant integral `F_f^H` of a Schwartz function `f` jumps across the wall `ξ_α = 1` of the
Cartan subgroup `H`. Harish-Chandra's jump relation computes the jump of every derivative of
`F_f^H` at a point of the wall where no other root is singular: it is a fixed multiple of the
Cayley-transformed derivative of the invariant integral `F_f^{H'}` of the Cartan subgroup `H'`
obtained from `H` by the Cayley transform along `α` (Bouaziz 1994, §3.2, condition I3 and the
jump data before it, printed p. 580; Knapp 1986, §XI.3, (11.36), printed p. 398, for the two
Cartan subgroups of `SL(2, ℝ)`, and §XI.4, item (3), printed pp. 402–403).
-/

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup

universe u v

/-- **Harish-Chandra's jump relation at a noncompact imaginary root** (Bouaziz 1994, §3.2,
the jump data `(s, H, Ψ, H', Ψ', c_α)` and condition I3, printed p. 580; Knapp 1986, §XI.3,
(11.36), printed p. 398, and §XI.4, item (3), printed pp. 402–403). Let `R` have connected real points, `𝔥` a θ-stable Cartan
subalgebra with Cartan subgroup `H` and `α` a noncompact imaginary root of `𝔥`.

A normalized root plane of `α` is a vector `T ∈ 𝔥 ∩ ⁰𝔤` with `Im α(T) = 1` and a noncompact
imaginary root plane `U, V ∈ 𝔭` of `α` (`IsNoncompactCartanRootPlane`) with `[U, V] = T`. The
statement asserts that one exists, and that for every one:

* the Cayley transform `𝔥' = ker α ⊕ ℝ V` is a θ-stable Cartan subalgebra of split rank one
  more than `𝔥`; `κ(Y) = Y − Im α(Y) T` maps `𝔥 ∩ ⁰𝔤` to `𝔥' ∩ ⁰𝔤`, and `V ∈ 𝔥' ∩ ⁰𝔤`;
* let `P` be a positive system for `𝔥` and `x = (s, z)` a point of the ρ-cover with
  `ξ_α(s) = 1` and `ξ_β(s) ≠ 1` for the roots `β ∈ P` other than `±α`. Then `s ∈ H'`, and for
  every positive system `P'` for `𝔥'` and every point `x'` over `s` of its ρ-cover, `x'` lies
  in `H̃''`, the points of the ρ-cover of `P'` where no imaginary root of `P'` is singular.
  Given compatible measures on `H\⁰G` and `H'\⁰G` for the same Haar measure
  of `⁰G`, there is `c ≠ 0` such that for every Schwartz function `f`, every smooth extension
  `E'` of `F_f^{H'}` to `H̃''` and every word `u = [Y₁, …, Y_k]` in `𝔥 ∩ ⁰𝔤`, the
  derivative `∂(u) F_f^H` has limits `L₁` and `L₂` along `t ↦ x exp~(tT)` as `t → 0⁺` and
  `t → 0⁻`, and
  `L₁ − L₂ = c · ∏_j (∂(κ(Y_j)) + i Im α(Y_j) ∂(V)) E'(x')`.

The operator `∏_j (∂(κ(Y_j)) + i Im α(Y_j) ∂(V))` is `∂(c_α u)` for the Cayley transform
`c_α = exp((π/2) ad(iU))` of `𝔥_ℂ` onto `𝔥'_ℂ`, which sends `Y` to `κ(Y) + i Im α(Y) V`
(`normalizedNoncompactCartanRootPlane_expAd` at `t = π/2`). -/
def InvariantIntegralJumpRelationStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    R.IsConnectedRealPoints →
    ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
    ∀ α : 𝔥 →ₗ[ℝ] ℂ, R.IsNoncompactImaginaryCartanRoot 𝔥 α →
      -- a normalized root plane of `α` exists
      (∃ (T : R.cartanZeroLieAlgebra 𝔥) (U V : R.lieAlgebra),
        (α (R.cartanZeroToCartan 𝔥 T)).im = 1 ∧ R.IsNoncompactCartanRootPlane α U V ∧
          ⁅U, V⁆ = (R.cartanZeroToCartan 𝔥 T : R.lieAlgebra)) ∧
      -- for every normalized root plane: the Cayley transform and the jump relation
      ∀ (T : R.cartanZeroLieAlgebra 𝔥) (U V : R.lieAlgebra),
        (α (R.cartanZeroToCartan 𝔥 T)).im = 1 → R.IsNoncompactCartanRootPlane α U V →
        ⁅U, V⁆ = (R.cartanZeroToCartan 𝔥 T : R.lieAlgebra) →
        ∃ (𝔥' : LieSubalgebra ℝ R.lieAlgebra) (V' : R.cartanZeroLieAlgebra 𝔥')
          (κ : R.cartanZeroLieAlgebra 𝔥 →ₗ[ℝ] R.cartanZeroLieAlgebra 𝔥'),
          (∀ X : R.lieAlgebra, X ∈ 𝔥' ↔
            ∃ Z : 𝔥, α Z = 0 ∧ ∃ b : ℝ, X = (Z : R.lieAlgebra) + b • V) ∧
          (V' : 𝔸) = (V : 𝔸) ∧
          (∀ Y : R.cartanZeroLieAlgebra 𝔥,
            (κ Y : 𝔸) = (Y : 𝔸) - (α (R.cartanZeroToCartan 𝔥 Y)).im • (T : 𝔸)) ∧
          R.IsThetaStableCartan 𝔥' ∧ R.splitRank 𝔥' = R.splitRank 𝔥 + 1 ∧
          ∀ P : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P →
          ∀ x : R.rhoCover 𝔥 P,
            -- `x = (s, z)` lies on the wall of `α` and on no other wall
            ((R.cartanRootCharacter 𝔥 α (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) = 1 →
            (∀ β ∈ P, β ≠ α → β ≠ -α →
              ((R.cartanRootCharacter 𝔥 β (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) ≠ 1) →
            ((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) ∈ R.cartanSubgroup 𝔥' ∧
            ∀ P' : Finset (𝔥' →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥' P' →
            ∀ x' : R.rhoCover 𝔥' P',
              ((x' : R.cartanSubgroup 𝔥' × ℂˣ).1 : R.zeroGroup) =
                ((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) →
              x' ∈ R.rhoCoverImaginaryRegularSet 𝔥' P' ∧
              ∀ (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
                (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure]
                [IsMulRightInvariant μH] (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
                (μH' : Measure (R.cartanSubgroup 𝔥')) [μH'.IsHaarMeasure]
                [IsMulRightInvariant μH'] (ν' : Measure (LeftQuotient (R.cartanSubgroup 𝔥'))),
                IsCompatible (R.cartanSubgroup 𝔥) μ μH ν →
                IsCompatible (R.cartanSubgroup 𝔥') μ μH' ν' →
                ∃ c : ℂ, c ≠ 0 ∧
                  ∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f →
                  ∀ E' : R.rhoCover 𝔥' P' → ℂ,
                    R.IsRhoCoverSmoothOn 𝔥' P' (R.rhoCoverImaginaryRegularSet 𝔥' P') E' →
                    (∀ y ∈ R.rhoCoverRegularSet 𝔥' P',
                      E' y = R.invariantIntegral 𝔥' P' ν' f y) →
                    ∀ word : List (R.cartanZeroLieAlgebra 𝔥),
                      ∃ L₁ L₂ : ℂ,
                        Tendsto (fun t : ℝ => R.rhoCoverExtend 𝔥 P
                            (R.rhoCoverIteratedDerivative 𝔥 P word
                              (R.invariantIntegral 𝔥 P ν f))
                            (R.rhoCoverCurve 𝔥 P (x : R.cartanSubgroup 𝔥 × ℂˣ) (t • T)))
                          (𝓝[>] 0) (𝓝 L₁) ∧
                        Tendsto (fun t : ℝ => R.rhoCoverExtend 𝔥 P
                            (R.rhoCoverIteratedDerivative 𝔥 P word
                              (R.invariantIntegral 𝔥 P ν f))
                            (R.rhoCoverCurve 𝔥 P (x : R.cartanSubgroup 𝔥 × ℂˣ) (t • T)))
                          (𝓝[<] 0) (𝓝 L₂) ∧
                        L₁ - L₂ = c * (word.foldr
                          (fun (Y : R.cartanZeroLieAlgebra 𝔥) (F : R.rhoCover 𝔥' P' → ℂ) =>
                            R.rhoCoverDerivative 𝔥' P' (κ Y) F +
                              (Complex.I * ((α (R.cartanZeroToCartan 𝔥 Y)).im : ℂ)) •
                                R.rhoCoverDerivative 𝔥' P' V' F) E') x'

end Langlands.RealReductive

end
