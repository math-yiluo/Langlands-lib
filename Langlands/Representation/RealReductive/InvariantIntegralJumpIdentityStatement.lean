import Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement
import Langlands.Representation.RealReductive.CompactCartanRootPlane

/-!
# The jump identity of the invariant integral at a noncompact imaginary root

The analytic part of Harish-Chandra's jump relation (Bouaziz 1994, §3.2, condition I3,
printed p. 580; Knapp 1986, §XI.3, (11.36), printed p. 398, and §XI.4, item (3), printed
pp. 402–403): at a point `x` of the ρ-cover of `H` on the wall of a noncompact imaginary root
`α` and on no other wall, the difference of the two one-sided limits of a derivative
`∂(u) F_f^H` along `t ↦ x exp~(tT)` is a fixed multiple of the Cayley-transformed derivative
of the invariant integral of the Cayley transform `H'` of `H` along `α`.

The proposition `InvariantIntegralJumpIdentityStatement` takes the normalized root plane
`(T, U, V)`, the Cayley transform `𝔥'` with its θ-stable Cartan property, the vector `V'`, the
map `κ` and the point `x'` of the ρ-cover of `𝔥'` in `H̃''` as hypotheses, and it assumes that
the one-sided limits exist. The module
`Langlands.Representation.RealReductive.InvariantIntegralJumpRelationReductionStatement`
states that this proposition and `InvariantIntegralRegularityStatement` imply
`InvariantIntegralJumpRelationStatement`.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup

universe u v

/-- **The jump identity of the invariant integral at a noncompact imaginary root**
(Bouaziz 1994, §3.2, the jump data `(s, H, Ψ, H', Ψ', c_α)` and condition I3, printed p. 580;
Knapp 1986, §XI.3, (11.36), printed p. 398, and §XI.4, item (3), printed pp. 402–403). Let `R`
have connected real points, `𝔥` a θ-stable Cartan subalgebra, `α` a noncompact imaginary root
of `𝔥` and `(T, U, V)` a normalized root plane of `α` (`Im α(T) = 1`,
`IsNoncompactCartanRootPlane α U V`, `[U, V] = T`). Let `𝔥' = ker α ⊕ ℝ V` be a θ-stable
Cartan subalgebra, `V' = V` in `𝔥' ∩ ⁰𝔤` and `κ(Y) = Y − Im α(Y) T`. Let `P` be a positive
system for `𝔥`, `x = (s, z)` a point of its ρ-cover with `ξ_α(s) = 1` and `ξ_β(s) ≠ 1` for
the other roots `β ∈ P`, `β ≠ ±α`, and `x'` a point over `s` of the ρ-cover of a positive
system `P'` for `𝔥'`, lying in `H̃''`. Then, for measures on `H\⁰G` and `H'\⁰G` compatible
with the same Haar measure of `⁰G`, there is `c ≠ 0` such that for every Schwartz function
`f`, every smooth extension `E'` of `F_f^{H'}` to `H̃''`, every word `u = [Y₁, …, Y_k]` in
`𝔥 ∩ ⁰𝔤` and all limits `L₁`, `L₂` of `∂(u) F_f^H` along `t ↦ x exp~(tT)` as `t → 0⁺` and
`t → 0⁻`,
`L₁ − L₂ = c · ∏_j (∂(κ(Y_j)) + i Im α(Y_j) ∂(V')) E'(x')`. -/
def InvariantIntegralJumpIdentityStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    R.IsConnectedRealPoints →
    ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
    ∀ α : 𝔥 →ₗ[ℝ] ℂ, R.IsNoncompactImaginaryCartanRoot 𝔥 α →
    ∀ (T : R.cartanZeroLieAlgebra 𝔥) (U V : R.lieAlgebra),
      (α (R.cartanZeroToCartan 𝔥 T)).im = 1 → R.IsNoncompactCartanRootPlane α U V →
      ⁅U, V⁆ = (R.cartanZeroToCartan 𝔥 T : R.lieAlgebra) →
    ∀ (𝔥' : LieSubalgebra ℝ R.lieAlgebra) (V' : R.cartanZeroLieAlgebra 𝔥')
      (κ : R.cartanZeroLieAlgebra 𝔥 →ₗ[ℝ] R.cartanZeroLieAlgebra 𝔥'),
      (∀ X : R.lieAlgebra, X ∈ 𝔥' ↔
        ∃ Z : 𝔥, α Z = 0 ∧ ∃ b : ℝ, X = (Z : R.lieAlgebra) + b • V) →
      (V' : 𝔸) = (V : 𝔸) →
      (∀ Y : R.cartanZeroLieAlgebra 𝔥,
        (κ Y : 𝔸) = (Y : 𝔸) - (α (R.cartanZeroToCartan 𝔥 Y)).im • (T : 𝔸)) →
      R.IsThetaStableCartan 𝔥' →
    ∀ P : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P →
    ∀ x : R.rhoCover 𝔥 P,
      -- `x = (s, z)` lies on the wall of `α` and on no other wall
      ((R.cartanRootCharacter 𝔥 α (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) = 1 →
      (∀ β ∈ P, β ≠ α → β ≠ -α →
        ((R.cartanRootCharacter 𝔥 β (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) ≠ 1) →
    ∀ P' : Finset (𝔥' →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥' P' →
    ∀ x' : R.rhoCover 𝔥' P',
      ((x' : R.cartanSubgroup 𝔥' × ℂˣ).1 : R.zeroGroup) =
        ((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) →
      x' ∈ R.rhoCoverImaginaryRegularSet 𝔥' P' →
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
          ∀ (word : List (R.cartanZeroLieAlgebra 𝔥)) (L₁ L₂ : ℂ),
            Tendsto (fun t : ℝ => R.rhoCoverExtend 𝔥 P
                (R.rhoCoverIteratedDerivative 𝔥 P word
                  (R.invariantIntegral 𝔥 P ν f))
                (R.rhoCoverCurve 𝔥 P (x : R.cartanSubgroup 𝔥 × ℂˣ) (t • T)))
              (𝓝[>] 0) (𝓝 L₁) →
            Tendsto (fun t : ℝ => R.rhoCoverExtend 𝔥 P
                (R.rhoCoverIteratedDerivative 𝔥 P word
                  (R.invariantIntegral 𝔥 P ν f))
                (R.rhoCoverCurve 𝔥 P (x : R.cartanSubgroup 𝔥 × ℂˣ) (t • T)))
              (𝓝[<] 0) (𝓝 L₂) →
            L₁ - L₂ = c * (word.foldr
              (fun (Y : R.cartanZeroLieAlgebra 𝔥) (F : R.rhoCover 𝔥' P' → ℂ) =>
                R.rhoCoverDerivative 𝔥' P' (κ Y) F +
                  (Complex.I * ((α (R.cartanZeroToCartan 𝔥 Y)).im : ℂ)) •
                    R.rhoCoverDerivative 𝔥' P' V' F) E') x'

end Langlands.RealReductive

end
