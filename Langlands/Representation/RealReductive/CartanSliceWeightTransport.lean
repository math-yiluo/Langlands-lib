import Langlands.Representation.RealReductive.CartanWeylTransport
import Langlands.Representation.RealReductive.FiniteDualSliceTrace
import Langlands.Algebra.HarishChandra.SplitCartanReductive

/-! # Finite trace data on an arbitrary Cartan slice -/

noncomputable section

open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra
  Langlands.Archimedean Langlands.Geometry.Manifold Langlands.LinearLieGroup
open scoped ContDiff Manifold TensorProduct BigOperators

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {F : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ F.Space]
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {ν₀ : 𝔱 →ₗ[ℝ] ℂ}

local notation "H" => R.cartanSliceSubalgebra 𝔱
local notation "J" => R.cartanSliceSubalgebra 𝔥
local notation "e𝔤" => LieEnvelopingEquiv.complex R.expChartLieEquiv
local notation "e" => R.finiteDimensionalHarishChandraEquiv F
local notation "dF" => harishChandraLieAction R F.toFrechet
local notation "d" => LieHom.comp dF (LieEquiv.toLieHom (LieEquiv.symm e𝔤))
local notation "ι" => Fin (Module.finrank ℂ F.Space)

variable {R}
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem action_slice_of_weight {x : harishChandraSpace R F.toFrechet} {μ : J →ₗ[ℂ] ℂ}
    (hx : ∀ y : J, d y x = μ y • x) (Y : 𝔥) :
    F.action (R.cartanSlice 𝔥 Y) (e x) =
      Complex.exp (μ (R.cartanSliceEquiv 𝔥 (1 ⊗ₜ[ℝ] Y))) • e x := by
  obtain ⟨ν, rfl⟩ := (R.cartanSliceFormEquiv 𝔥).surjective μ
  rw [R.cartanSliceFormEquiv_apply, R.cartanSliceForm_apply_equiv,
    LinearMap.liftBaseChange_tmul, one_smul]
  refine finiteDimensionalAction_exp_of_mem_weight
    (isHarishChandraModuleOf_harishChandra R F.toFrechet) (ν := ν) ?_ Y
  rw [R.compactCartanWeightSpace_eq_lieHomWeightSpace]
  apply mem_lieHomWeightSpace.mpr
  intro Z
  have hy := hx (LieEquiv.lieSubalgebraMap (R.complexCartanSubalgebra 𝔥) e𝔤 Z)
  change dF ((e𝔤).symm ((e𝔤) Z)) x = R.cartanSliceForm 𝔥 ν _ • x at hy
  rw [LieEquiv.symm_apply_apply, R.cartanSliceForm_apply_transport] at hy
  exact hy

theorem nonempty_sliceTransport
    (h𝔱 : R.IsCartanSubalgebra 𝔱) (h𝔥 : R.IsCartanSubalgebra 𝔥) :
    Nonempty (CartanModuleTransport d H J) := by
  have := (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱).isCartanSubalgebra
  have := (R.isSplitCartan_cartanSliceSubalgebra 𝔥 h𝔥).isCartanSubalgebra
  have := Module.Finite.equiv (e).symm
  exact CartanModuleTransport.nonempty _ _ _

variable (A : CartanModuleTransport
  ((harishChandraLieAction R F.toFrechet).comp
    (LieEnvelopingEquiv.complex R.expChartLieEquiv).symm.toLieHom)
  (R.cartanSliceSubalgebra 𝔱) (R.cartanSliceSubalgebra 𝔥))

omit [FiniteDimensional ℂ F.Space] in
theorem cartanSliceParameterCharacter_transport (h𝔱 : R.IsCartanSubalgebra 𝔱)
    (h𝔥 : R.IsCartanSubalgebra 𝔥) (Λ : H →ₗ[ℂ] ℂ) :
    R.cartanSliceParameterCharacter h𝔥 (A.formEquiv Λ) =
      R.cartanSliceParameterCharacter h𝔱 Λ := by
  unfold cartanSliceParameterCharacter
  rw [A.parameterCharacter (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱)
    (R.isSplitCartan_cartanSliceSubalgebra 𝔥 h𝔥)]

namespace FiniteDimensionalCartanTraceData

variable (D : R.FiniteDimensionalCartanTraceData 𝔱 F Δ ν₀)

/-- The basis obtained by applying the Cartan transport on the finite module. -/
def sliceBasis : Module.Basis ι ℂ F.Space :=
  D.basis.map (((e).symm.trans A.T).trans e)

theorem action_slice (Y : 𝔥) (i : ι) :
    F.action (R.cartanSlice 𝔥 Y) (sliceBasis A D i) =
      Complex.exp (A.formEquiv (R.cartanSliceForm 𝔱 (D.weight i))
        (R.cartanSliceEquiv 𝔥 (1 ⊗ₜ[ℝ] Y))) • sliceBasis A D i :=
  action_slice_of_weight (A.weight (D.weight_slice i)) Y

local notation "W" => rootReflectionGroup H
local notation "W'" => rootReflectionGroup J

/-- The order of the stabilizer on the initial compact Cartan. -/
def wallOrder (R : RealReductiveGroup 𝔸 G) {𝔞 : LieSubalgebra ℝ R.lieAlgebra}
    (lam : 𝔞 →ₗ[ℝ] ℂ) : ℕ :=
  Nat.card {w : rootReflectionGroup (R.cartanSliceSubalgebra 𝔞) //
    w.val (R.cartanSliceForm 𝔞 lam) = R.cartanSliceForm 𝔞 lam}

theorem wallOrder_pos (h𝔱 : R.IsCompactCartan 𝔱) (lam : 𝔱 →ₗ[ℝ] ℂ) :
    0 < wallOrder R lam := by
  have : Finite W := (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱.1).finite_rootReflectionGroup
  have : Nonempty {w : W // w.val (R.cartanSliceForm 𝔱 lam) = R.cartanSliceForm 𝔱 lam} :=
    ⟨1, rfl⟩
  exact Nat.card_pos

/-- The translated trace expansions on any Cartan fixed pointwise by the base element,
with the same stabilizer order as on the compact Cartan. -/
theorem exists_sliceTracePair {mu lam : 𝔱 →ₗ[ℝ] ℂ}
    (D : R.FiniteDimensionalCartanTraceData 𝔱 F Δ (-mu))
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (hlam : ∀ X, (lam X).re = 0) (hdom : R.IsDominant 𝔱 Δ lam)
    (hinj : Function.Injective fun s : W => s.val (R.cartanSliceForm 𝔱 (lam + mu)))
    (h𝔥 : R.IsCartanSubalgebra 𝔥) {g : G} (hfix : ∀ X ∈ 𝔥, R.adjoint g X = X) :
    ∃ (Λ₀ Λ₁ : J →ₗ[ℂ] ℂ) (μ : ι → J →ₗ[ℂ] ℂ) (c a : ι → ℂ),
      R.compactCartanCentralCharacter h𝔱 hΔ lam = R.cartanSliceParameterCharacter h𝔥 Λ₀ ∧
      R.compactCartanCentralCharacter h𝔱 hΔ (lam + mu) = R.cartanSliceParameterCharacter h𝔥 Λ₁ ∧
      wallOrder R lam = Nat.card {s : W' // s.val Λ₀ = Λ₀} ∧
      Function.Injective (fun s : W' => s.val Λ₁) ∧ IsUniqueWallShift W' Λ₀ Λ₁ μ ∧
      (∀ (s : W') i, s.val Λ₁ + μ i = s.val Λ₀ → c i * a i = 1) ∧
      R.HasCartanSliceTraceSum F.finiteDual g (-μ) c ∧ R.HasCartanSliceTraceSum F g μ a := by
  obtain ⟨B⟩ := nonempty_sliceTransport (F := F) h𝔱.1 h𝔥
  let μ := fun i => B.formEquiv (R.cartanSliceForm 𝔱 (D.weight i))
  let b := sliceBasis B D
  have hs := B.uniqueWallShift (D.uniqueWallShift h𝔱 hΔ hlam hdom)
  have he := action_slice B D
  refine ⟨_, _, μ, sliceDiagonal F b g⁻¹, sliceDiagonal F b g, ?_, ?_,
    B.card_stabilizer (R.cartanSliceForm 𝔱 lam), B.injective_orbit hinj, hs,
    R.sliceDiagonal_inv_mul μ b he hfix hs,
    R.hasCartanSliceTraceSum_finiteDual μ b he hfix,
    R.hasCartanSliceTraceSum_of_weightBasis g μ b he⟩
  · rw [cartanSliceParameterCharacter_transport B h𝔱.1 h𝔥, R.cartanSliceParameterCharacter_form h𝔱 hΔ]
  · rw [cartanSliceParameterCharacter_transport B h𝔱.1 h𝔥, R.cartanSliceParameterCharacter_form h𝔱 hΔ]

end FiniteDimensionalCartanTraceData
end Langlands.RealReductive.RealReductiveGroup
