import Langlands.Global.HermitianLevelSum
import Langlands.Global.PrimitiveAdelicMinimum
import Langlands.Global.InfiniteAdelicRealTrace
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-! # Rational levels with compact support at the finite places -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Set NumberField
open Langlands.Shimura
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

open InfiniteAdelicGroupPoints PrimitiveAdelicHeight

local notation "Af" => FiniteAdeles ℚ

section Rational

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
local notation "Vr" => ℝ ⊗[ℚ] V
local notation "Vf" => Af ⊗[ℚ] V
private local instance : TopologicalSpace Vr := moduleTopology ℝ Vr
private local instance : TopologicalSpace Vf := moduleTopology Af Vf

/-- A compact box at the real and finite places contains only finitely many
simultaneous diagonal images from a rational vector space. -/
theorem finite_rational_levels {K : Set Vr} {L : Set Vf} (hK : IsCompact K) (hL : IsCompact L) :
    {x : V | (1 : ℝ) ⊗ₜ[ℚ] x ∈ K ∧ (1 : Af) ⊗ₜ[ℚ] x ∈ L}.Finite := by
  let n := finrank ℚ V
  let b := Module.finBasis ℚ V
  let := realAlgebra ℚ
  have hc : Continuous (algebraMap ℝ (InfiniteAdeles ℚ)) := by
    apply continuous_pi
    intro v
    let := InfinitePlaceGroupPoints.completionRCLike ℚ v
    exact continuous_algebraMap ℝ v.Completion
  let g : Vr × Vf → PrimitiveAdelicHeight.Vector ℚ n := fun p i =>
    (algebraMap ℝ (InfiniteAdeles ℚ) ((b.baseChange ℝ).coord i p.1),
      (b.baseChange Af).coord i p.2)
  have hg : Continuous g := continuous_pi fun i =>
    (hc.comp ((IsModuleTopology.continuous_of_linearMap ((b.baseChange ℝ).coord i)).comp
      continuous_fst)).prodMk ((IsModuleTopology.continuous_of_linearMap
        ((b.baseChange Af).coord i)).comp continuous_snd)
  have hfin := finite_inter_rational_range ℚ n _ ((hK.prod hL).image hg)
  refine (hfin.preimage ((rational_injective ℚ n).comp b.equivFun.injective).injOn).subset ?_
  intro x hx
  refine ⟨⟨((1 : ℝ) ⊗ₜ[ℚ] x, (1 : Af) ⊗ₜ[ℚ] x), hx, ?_⟩, b.equivFun x, rfl⟩
  funext i
  change (algebraMap ℝ (InfiniteAdeles ℚ) ((b.baseChange ℝ).repr ((1 : ℝ) ⊗ₜ[ℚ] x) i),
    (b.baseChange Af).repr ((1 : Af) ⊗ₜ[ℚ] x) i) =
      (algebraMap ℚ (InfiniteAdeles ℚ) (b.repr x i), algebraMap ℚ Af (b.repr x i))
  simp only [Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  exact Prod.ext (DFunLike.congr_fun (Subsingleton.elim
    ((algebraMap ℝ (InfiniteAdeles ℚ)).comp (algebraMap ℚ ℝ))
      (algebraMap ℚ (InfiniteAdeles ℚ))) _) rfl

/-- Compact support at finite places implies local finiteness at infinity for
any injectively indexed family of rational levels. -/
theorem hasFiniteLevelSupport_rational {I : Type*} (e : I → V) (he : Function.Injective e)
    (w : I → ℂ) {L : Set Vf} (hL : IsCompact L) (hw : ∀ i, w i ≠ 0 → (1 : Af) ⊗ₜ[ℚ] e i ∈ L) :
    HasFiniteLevelSupport (fun i => (1 : ℝ) ⊗ₜ[ℚ] e i) w := by
  intro K hK
  exact ((finite_rational_levels hK hL).preimage he.injOn).subset fun i hi =>
    ⟨hi.1, hw i hi.2⟩

end Rational

section Hermitian

variable {B : Type*} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B)
local notation "A" => ℝ ⊗[ℚ] B
local notation "Bf" => Af ⊗[ℚ] B

/-- The rational symmetric subspace indexing the Hermitian fibers. -/
abbrev rationalLevels : Submodule ℚ B := LinearMap.ker (σ.linear - LinearMap.id)

/-- The real component of a rational symmetric level. -/
def realLevel (b : rationalLevels σ) : A := (1 : ℝ) ⊗ₜ[ℚ] (b : B)

/-- The finite component of a rational symmetric level. -/
def finiteLevel (b : rationalLevels σ) : Bf := (1 : Af) ⊗ₜ[ℚ] (b : B)

theorem realLevel_injective : Function.Injective (realLevel σ) := by
  intro x y h
  apply Subtype.ext
  exact Algebra.TensorProduct.includeRight_injective (algebraMap ℚ ℝ).injective h

theorem realLevel_symmetric (b : rationalLevels σ) :
    σ.baseChange ℝ (realLevel σ b) = realLevel σ b := by
  have h : σ b = b := sub_eq_zero.mp b.property
  rw [realLevel, AlgebraInvolution.baseChange_tmul, h]

variable [Module.Finite ℚ B]
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : TopologicalSpace Bf := moduleTopology Af Bf

variable {E W : Type*} [MeasurableSpace (ℝ ⊗[ℚ] B)ˣ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W]
  (w : rationalLevels σ → ℂ) (q : E → (ℝ ⊗[ℚ] B)) (j : W →ₗ[ℝ] (ℝ ⊗[ℚ] B))
  (dx : Measure E) (dw : Measure W) (dy : Measure (ℝ ⊗[ℚ] B)ˣ)
  (f : E → (ℝ ⊗[ℚ] B)ˣ → (ℝ ⊗[ℚ] B) → ℂ) (κ : (ℝ ⊗[ℚ] B) → ℂ)
  [BorelSpace E] [FiniteDimensional ℝ E] [dx.IsAddHaarMeasure]
  [BorelSpace W] [FiniteDimensional ℝ W] [dw.IsAddHaarMeasure]
  [MeasurableMul (ℝ ⊗[ℚ] B)ˣ] [dy.IsMulLeftInvariant]

/-- The uniform chart bound forces vanishing of every rational coefficient
when its finite component is confined to a compact set. -/
theorem rationalWeight_eq_zero_of_chartLevelSum {n d : ℕ}
    (hE : finrank ℝ E = 2 * n) (hn : 0 < n) (hW : finrank ℝ W = d)
    (hq : ∀ x, σ.baseChange ℝ (q x) = q x) (hj : ∀ u, σ.baseChange ℝ (j u) = -j u)
    (hquad : ∀ (r : ℝ) x, q (r • x) = r ^ 2 • q x)
    (hf : (∫ x, ∫ u, ∫ y, f x y (j u) ∂dy ∂dw ∂dx) = 1)
    {L : Set Bf} (hL : IsCompact L) (hw : ∀ i, w i ≠ 0 → finiteLevel σ i ∈ L)
    (hκ : HasCompactSupport κ) (hc : ContinuousAt κ 0) (h0 : κ 0 ≠ 0)
    {M : ℝ} (hM : ∀ t : ℝˣ, 0 < (t : ℝ) → ∀ a,
      ‖chartLevelSum w (σ.baseChange ℝ) q j dx dw dy (realLevel σ) f κ (n + 2 * d) t a‖ ≤ M)
    (b : rationalLevels σ) : w b = 0 := by
  have : Countable B := (Module.finBasis ℚ B).equivFun.injective.countable
  exact weight_eq_zero_of_chartLevelSum w (σ.baseChange ℝ) q j dx dw dy (realLevel σ) f κ
    hE hn hW hq hj hquad (realLevel_symmetric σ) hf (realLevel_injective σ)
    (hasFiniteLevelSupport_rational _ Subtype.val_injective w hL hw) hκ hc h0 hM b

end Hermitian

end Langlands.Global.WeilSiegel
