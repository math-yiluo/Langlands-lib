import Langlands.Representation.Archimedean.HarishChandraPair
import Langlands.Representation.RealReductive.LieAlgebra

/-!
# The pair `(𝔤_ℂ, K)` of a linear real reductive group

A pair `(𝔤, K)` in the sense of Knapp–Vogan, *Cohomological Induction and Unitary
Representations* (1995), (1.64), printed p. 67, consists of a complex Lie algebra `𝔤`, a group
`K` whose complexified Lie algebra `𝔨` is a subalgebra of `𝔤`, and an action `Ad` of `K` on `𝔤`
by automorphisms extending the adjoint action. For a linear real reductive group
`R : RealReductiveGroup 𝔸 G` this module packages the data of `R` as pair data
`R.harishChandraPair : HarishChandraPair R.maximalCompact R.complexLieAlgebra` in the sense of
the module `Langlands.Representation.Archimedean.HarishChandraPair`:

* `R.maximalCompactAdjoint`: the adjoint action of `K = R.maximalCompact` on the real Lie
  algebra `R.lieAlgebra`, conjugation `X ↦ k X k⁻¹` in `𝔸`, taken from the Library's
  `Langlands.LinearLieGroup.IsExpLieAlgebra.adjoint` for `R.isExpLieAlgebra`; it acts by Lie
  algebra automorphisms (`maximalCompactAdjoint_lie`) and preserves the `†`-skew subalgebra
  `R.realKAlgebra` (`maximalCompactAdjoint_mem_realKAlgebra`);
* `R.pairAdjoint`: its complex-linear extension `Ad(k) = 1 ⊗ Ad(k)` to
  `R.complexLieAlgebra = ℂ ⊗_ℝ R.lieAlgebra`, a representation of `K` by Lie algebra
  automorphisms preserving `R.kAlgebra`;
* `R.IsPairTangent γ x`: the tangent relation of curves in `K`. The curve `γ` passes through
  `1` at `0` and `x = 1 ⊗ Y` for some `Y ∈ R.lieAlgebra` such that the curve
  `t ↦ toUnits (γ t)` in `𝔸` has derivative `Y` at `0`;
* `R.harishChandraPair`: the pair data, with `kAlgebra := R.kAlgebra`, real form the image
  `1 ⊗ R.lieAlgebra` of `R.lieAlgebra`, `ad := R.pairAdjoint` and
  `IsTangent := R.IsPairTangent`.

The module does not prove the properties listed in `HarishChandraPair.IsCompatible`, nor that
`R.maximalCompact` is compact. See `Pair.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.LinearLieGroup Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

namespace RealReductiveGroup

/-! ## The adjoint action of `K` on the real Lie algebra -/

/-- **The adjoint action of `K` on `R.lieAlgebra`**: `k ∈ R.maximalCompact` acts by the
Library's `IsExpLieAlgebra.adjoint` of the image of `G` in `𝔸ˣ` at `toUnits k`, that is, by
conjugation `X ↦ toUnits k * X * (toUnits k)⁻¹` in `𝔸` (`coe_maximalCompactAdjoint`). -/
def maximalCompactAdjoint : R.maximalCompact →* (R.lieAlgebra ≃ₗ[ℝ] R.lieAlgebra) where
  toFun k :=
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    haveI := moduleNormedRing_completeSpace 𝔸
    R.isExpLieAlgebra.adjoint (R.toUnits.rangeRestrict (k : G))
  map_one' := by
    ext X
    change ((R.toUnits 1 : 𝔸ˣ) : 𝔸) * (X : 𝔸) * (((R.toUnits 1)⁻¹ : 𝔸ˣ) : 𝔸) = X
    simp
  map_mul' k k' := by
    ext X
    change ((R.toUnits ((k : G) * k') : 𝔸ˣ) : 𝔸) * (X : 𝔸) *
        (((R.toUnits ((k : G) * k'))⁻¹ : 𝔸ˣ) : 𝔸) =
      ((R.toUnits k : 𝔸ˣ) : 𝔸) * (((R.toUnits k' : 𝔸ˣ) : 𝔸) * (X : 𝔸) *
        (((R.toUnits k')⁻¹ : 𝔸ˣ) : 𝔸)) * (((R.toUnits k)⁻¹ : 𝔸ˣ) : 𝔸)
    simp only [map_mul, mul_inv_rev, Units.val_mul, mul_assoc]

/-- `Ad(k) X = k X k⁻¹`, computed in `𝔸`. -/
@[simp] theorem coe_maximalCompactAdjoint (k : R.maximalCompact) (X : R.lieAlgebra) :
    ((R.maximalCompactAdjoint k X : R.lieAlgebra) : 𝔸) =
      ((R.toUnits k : 𝔸ˣ) : 𝔸) * (X : 𝔸) * (((R.toUnits k)⁻¹ : 𝔸ˣ) : 𝔸) :=
  rfl

/-- `Ad(k)` is a Lie algebra automorphism of `R.lieAlgebra`:
`k (X Y - Y X) k⁻¹ = (k X k⁻¹)(k Y k⁻¹) - (k Y k⁻¹)(k X k⁻¹)`. -/
theorem maximalCompactAdjoint_lie (k : R.maximalCompact) (X Y : R.lieAlgebra) :
    R.maximalCompactAdjoint k ⁅X, Y⁆ =
      ⁅R.maximalCompactAdjoint k X, R.maximalCompactAdjoint k Y⁆ := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, coe_maximalCompactAdjoint, coe_maximalCompactAdjoint,
    coe_maximalCompactAdjoint, LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
    LieRing.of_associative_ring_bracket]
  set u := R.toUnits k
  have h : ((u⁻¹ : 𝔸ˣ) : 𝔸) * (u : 𝔸) = 1 := u.inv_mul
  calc (u : 𝔸) * ((X : 𝔸) * Y - Y * X) * ((u⁻¹ : 𝔸ˣ) : 𝔸)
      = (u : 𝔸) * X * 1 * Y * ((u⁻¹ : 𝔸ˣ) : 𝔸) -
          (u : 𝔸) * Y * 1 * X * ((u⁻¹ : 𝔸ˣ) : 𝔸) := by noncomm_ring
    _ = _ := by rw [← h]; noncomm_ring

/-- `Ad(k)` preserves the `†`-skew subalgebra `𝔨₀ = R.realKAlgebra` for `k ∈ K`: since
`k† k = 1`, `(k X k⁻¹)† = k X† k⁻¹ = -(k X k⁻¹)` when `X† = -X`. -/
theorem maximalCompactAdjoint_mem_realKAlgebra (k : R.maximalCompact) {X : R.lieAlgebra}
    (hX : X ∈ R.realKAlgebra) : R.maximalCompactAdjoint k X ∈ R.realKAlgebra := by
  rw [mem_realKAlgebra] at hX ⊢
  have hk : R.dagger ((R.toUnits k : 𝔸ˣ) : 𝔸) * ((R.toUnits k : 𝔸ˣ) : 𝔸) = 1 :=
    (R.mem_maximalCompact_iff_dagger_mul_self k).mp k.2
  rw [coe_maximalCompactAdjoint]
  set u := R.toUnits k
  have h₁ : R.dagger (u : 𝔸) = ((u⁻¹ : 𝔸ˣ) : 𝔸) := by
    calc R.dagger (u : 𝔸) = R.dagger (u : 𝔸) * ((u : 𝔸) * ((u⁻¹ : 𝔸ˣ) : 𝔸)) := by
          rw [u.mul_inv, mul_one]
      _ = ((u⁻¹ : 𝔸ˣ) : 𝔸) := by rw [← mul_assoc, hk, one_mul]
  have h₂ : R.dagger ((u⁻¹ : 𝔸ˣ) : 𝔸) = u := by
    rw [← h₁, R.dagger.apply_apply]
  rw [R.dagger.apply_mul, R.dagger.apply_mul, h₁, h₂, hX]
  noncomm_ring

/-! ## The adjoint action of `K` on the complexified Lie algebra -/

/-- **The adjoint action of `K` on `𝔤_ℂ`**: the complex-linear extension
`1 ⊗ Ad(k) = (R.maximalCompactAdjoint k).baseChange ℂ` of the adjoint action of `k` on
`R.lieAlgebra` to `R.complexLieAlgebra = ℂ ⊗_ℝ R.lieAlgebra`. -/
def pairAdjoint : Representation ℂ R.maximalCompact R.complexLieAlgebra where
  toFun k := (R.maximalCompactAdjoint k : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra).baseChange ℂ
  map_one' := by
    rw [map_one]
    exact LinearMap.baseChange_one ℝ R.lieAlgebra
  map_mul' k k' := by
    rw [map_mul, LinearEquiv.coe_toLinearMap_mul]
    exact LinearMap.baseChange_mul _ _

/-- `Ad(k) (z ⊗ X) = z ⊗ Ad(k) X`. -/
@[simp] theorem pairAdjoint_tmul (k : R.maximalCompact) (z : ℂ) (X : R.lieAlgebra) :
    R.pairAdjoint k (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] R.maximalCompactAdjoint k X :=
  rfl

/-- `Ad(k)` as a homomorphism of real Lie algebras of `R.lieAlgebra`. -/
def maximalCompactLieAdjoint (k : R.maximalCompact) : R.lieAlgebra →ₗ⁅ℝ⁆ R.lieAlgebra :=
  { (R.maximalCompactAdjoint k : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) with
    map_lie' := fun {X Y} => R.maximalCompactAdjoint_lie k X Y }

/-- `R.pairAdjoint k` is Mathlib's extension of scalars
`LieAlgebra.ExtendScalars.map (AlgHom.id ℝ ℂ)` of the real Lie algebra homomorphism
`R.maximalCompactLieAdjoint k`. -/
theorem pairAdjoint_apply_eq_extendScalars (k : R.maximalCompact) (x : R.complexLieAlgebra) :
    R.pairAdjoint k x =
      LieAlgebra.ExtendScalars.map (AlgHom.id ℝ ℂ) (R.maximalCompactLieAdjoint k) x := by
  induction x using TensorProduct.inductionOn with
  | tmul z X => rfl
  | add x y hx hy => rw [map_add, hx, hy, map_add]

/-- `Ad(k)` is a Lie algebra automorphism of `𝔤_ℂ`, being the extension of scalars of the Lie
algebra automorphism `Ad(k)` of `R.lieAlgebra`. -/
theorem pairAdjoint_lie (k : R.maximalCompact) (x y : R.complexLieAlgebra) :
    R.pairAdjoint k ⁅x, y⁆ = ⁅R.pairAdjoint k x, R.pairAdjoint k y⁆ := by
  rw [pairAdjoint_apply_eq_extendScalars, pairAdjoint_apply_eq_extendScalars,
    pairAdjoint_apply_eq_extendScalars]
  exact LieHom.map_lie _ x y

/-- `Ad(k)` preserves `𝔨 = R.kAlgebra`, the complex span of `1 ⊗ 𝔨₀`
(`kAlgebra_toSubmodule_eq_span`), because `Ad(k)` preserves `𝔨₀`. -/
theorem pairAdjoint_mem_kAlgebra (k : R.maximalCompact) {x : R.complexLieAlgebra}
    (hx : x ∈ R.kAlgebra) : R.pairAdjoint k x ∈ R.kAlgebra := by
  have hle : R.kAlgebra.toSubmodule ≤ R.kAlgebra.toSubmodule.comap (R.pairAdjoint k) := by
    conv_lhs => rw [kAlgebra_toSubmodule_eq_span]
    rw [Submodule.span_le]
    rintro _ ⟨X, hX, rfl⟩
    change R.pairAdjoint k ((1 : ℂ) ⊗ₜ[ℝ] X) ∈ R.kAlgebra.toSubmodule
    rw [pairAdjoint_tmul, kAlgebra_toSubmodule]
    exact Submodule.tmul_mem_baseChange_of_mem _
      (R.maximalCompactAdjoint_mem_realKAlgebra k hX)
  exact hle hx

/-! ## Tangent curves in `K` -/

/-- **The tangent relation of curves in `K`**: the curve `γ : ℝ → R.maximalCompact` passes
through `1` at `0`, and `x = 1 ⊗ Y` for some `Y ∈ R.lieAlgebra` such that the curve
`t ↦ toUnits (γ t)` in `𝔸` has derivative `Y` at `0`. The derivative is Mathlib's `HasDerivAt`
for the module topology of `𝔸`; since `𝔸` is finite-dimensional, it is the Fréchet derivative
for any norm on `𝔸`, for instance `moduleNormedRing 𝔸`. -/
def IsPairTangent (γ : ℝ → R.maximalCompact) (x : R.complexLieAlgebra) : Prop :=
  γ 0 = 1 ∧ ∃ Y : R.lieAlgebra, x = (1 : ℂ) ⊗ₜ[ℝ] Y ∧
    HasDerivAt (fun t : ℝ => ((R.toUnits (γ t : G) : 𝔸ˣ) : 𝔸)) (Y : 𝔸) 0

/-- For `Y ∈ 𝔨₀ = R.realKAlgebra`, `exp Y` lies in `K`: `(exp Y)† exp Y = exp (-Y) exp Y = 1`. -/
theorem exp_mem_maximalCompact {Y : R.lieAlgebra} (hY : Y ∈ R.realKAlgebra) :
    R.exp Y ∈ R.maximalCompact := by
  rw [mem_maximalCompact_iff_dagger_mul_self]
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  have h : R.dagger ((R.toUnits (R.exp Y) : 𝔸ˣ) : 𝔸) =
      (((R.toUnits (R.exp Y))⁻¹ : 𝔸ˣ) : 𝔸) := by
    rw [toUnits_exp, coe_expUnit, involution_apply_exp, (mem_realKAlgebra R).mp hY,
      coe_expUnit_inv]
  rw [h, Units.inv_mul]

/-- The one-parameter subgroup `t ↦ exp (t Y)` of `K`, for `Y ∈ 𝔨₀ = R.realKAlgebra`. -/
def maximalCompactOneParameter {Y : R.lieAlgebra} (hY : Y ∈ R.realKAlgebra) (t : ℝ) :
    R.maximalCompact :=
  ⟨R.exp (t • Y), R.exp_mem_maximalCompact (R.realKAlgebra.smul_mem t hY)⟩

/-- For `Y ∈ 𝔨₀`, the one-parameter subgroup `t ↦ exp (t Y)` of `K` is a tangent curve with
tangent vector `1 ⊗ Y`. Hence every element of `1 ⊗ 𝔨₀` is a tangent vector, and these span
`R.kAlgebra` over `ℂ` (`kAlgebra_toSubmodule_eq_span`). -/
theorem isPairTangent_maximalCompactOneParameter {Y : R.lieAlgebra}
    (hY : Y ∈ R.realKAlgebra) :
    R.IsPairTangent (R.maximalCompactOneParameter hY) ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
  refine ⟨?_, Y, rfl, ?_⟩
  · apply Subtype.ext
    change R.exp ((0 : ℝ) • Y) = 1
    apply R.toUnits_injective
    let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    have := moduleNormedRing_completeSpace 𝔸
    rw [zero_smul, toUnits_exp, map_one]
    apply Units.ext
    rw [coe_expUnit, Units.val_one]
    exact NormedSpace.exp_zero
  · let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    have := moduleNormedRing_completeSpace 𝔸
    have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Y : 𝔸) 0
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
    convert h using 1
    funext t
    exact R.coe_toUnits_exp (t • Y)

/-! ## The pair -/

/-- **The pair `(𝔤_ℂ, K)` of a linear real reductive group** (Knapp–Vogan 1995, (1.64)): the
complex Lie algebra `R.complexLieAlgebra = ℂ ⊗_ℝ 𝔤`, the group `K = R.maximalCompact`, the
subalgebra `𝔨 = R.kAlgebra` (the complex span of `1 ⊗ 𝔨₀`), the real form
`1 ⊗ 𝔤 ⊆ 𝔤_ℂ`, the adjoint action `R.pairAdjoint` (`Ad(k) = 1 ⊗ Ad(k)`, conjugation by
`toUnits k`) and the tangent relation `R.IsPairTangent`. -/
def harishChandraPair : HarishChandraPair R.maximalCompact R.complexLieAlgebra where
  kAlgebra := R.kAlgebra
  realForm := Set.range fun X : R.lieAlgebra => (1 : ℂ) ⊗ₜ[ℝ] X
  ad := R.pairAdjoint
  ad_lie := R.pairAdjoint_lie
  ad_mem_kAlgebra k _ hx := R.pairAdjoint_mem_kAlgebra k hx
  IsTangent := R.IsPairTangent

@[simp] theorem harishChandraPair_kAlgebra : R.harishChandraPair.kAlgebra = R.kAlgebra :=
  rfl

@[simp] theorem harishChandraPair_realForm :
    R.harishChandraPair.realForm = Set.range fun X : R.lieAlgebra => (1 : ℂ) ⊗ₜ[ℝ] X :=
  rfl

@[simp] theorem harishChandraPair_ad : R.harishChandraPair.ad = R.pairAdjoint :=
  rfl

@[simp] theorem harishChandraPair_isTangent :
    R.harishChandraPair.IsTangent = R.IsPairTangent :=
  rfl

end RealReductiveGroup

end Langlands.RealReductive
