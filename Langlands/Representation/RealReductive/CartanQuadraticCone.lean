import Langlands.Representation.RealReductive.CompactCartanReflectionList
import Langlands.Representation.RealReductive.CartanAdaptedPositiveSystem
import Langlands.Representation.RealReductive.CartanDimension
import Langlands.Representation.RealReductive.IwasawaHeightFlow
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The regular cone for the negative trace form on a theta-stable Cartan -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Analysis MeasureTheory Filter Module
open scoped ContDiff _root_.Topology

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- The restriction of the Cartan involution to the Cartan algebra. -/
def cartanPhaseInvolution (hh : R.IsThetaStableCartan 𝔥) : 𝔥 →ₗ[ℝ] 𝔥 :=
  (-R.daggerLie.comp 𝔥.incl.toLinearMap).codRestrict 𝔥.toSubmodule fun x =>
    𝔥.neg_mem (daggerLie_mem_of_isThetaStableCartan hh x x.2)

theorem cartanPhaseInvolution_sq (hh : R.IsThetaStableCartan 𝔥) (x : 𝔥) :
    cartanPhaseInvolution hh (cartanPhaseInvolution hh x) = x := by
  apply Subtype.ext
  change -R.daggerLie (-R.daggerLie x) = _
  rw [map_neg, neg_neg, R.daggerLie_daggerLie]

theorem cartanPhaseInvolution_pos (hh : R.IsThetaStableCartan 𝔥) (x : 𝔥) (hx : x ≠ 0) :
    0 < R.compactCartanPhase 𝔥 (cartanPhaseInvolution hh x) x := by
  change 0 < -R.lieAlgebraTraceForm (-R.daggerLie x) x
  rw [map_neg, LinearMap.neg_apply, neg_neg, R.lieAlgebraTraceForm_symmetric]
  exact R.lieAlgebraTraceForm_daggerLie_pos (fun h => hx (Subtype.ext h))

theorem cartanPhaseInvolution_adjoint (hh : R.IsThetaStableCartan 𝔥) (x y : 𝔥) :
    R.compactCartanPhase 𝔥 (cartanPhaseInvolution hh x) y =
      R.compactCartanPhase 𝔥 x (cartanPhaseInvolution hh y) := by
  change -R.lieAlgebraTraceForm (-R.daggerLie x) y = -R.lieAlgebraTraceForm x (-R.daggerLie y)
  simp only [map_neg, LinearMap.neg_apply, neg_neg, lieAlgebraTraceForm_apply, coe_daggerLie]
  rw [← R.regularTrace_dagger (R.dagger (x : A) * (y : A)), R.dagger.apply_mul,
    R.dagger.apply_apply, regularTrace_mul_swap]

open private cartanRoot_conj_dagger from Langlands.Representation.RealReductive.CartanAdaptedPositiveSystem

theorem isRegularElement_dilate (hh : R.IsThetaStableCartan 𝔥) {x : 𝔥}
    (hx : R.IsRegularElement 𝔥 x) (b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    R.IsRegularElement 𝔥 (b • (x + cartanPhaseInvolution hh x) + c • (x - cartanPhaseInvolution hh x)) := by
  intro α hα he
  have ha : α (cartanPhaseInvolution hh x) = -(starRingEnd ℂ (α x)) := by
    change α (-(⟨R.daggerLie x, daggerLie_mem_of_isThetaStableCartan hh x x.2⟩ : 𝔥)) = _
    rw [map_neg, ← cartanRoot_conj_dagger hh hα x, Complex.conj_conj]
  simp only [map_add, map_sub, map_smul, ha, Complex.real_smul] at he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp [Complex.mul_re, Complex.mul_im] at hr hi
  apply hx α hα
  apply Complex.ext
  · simp only [Complex.zero_re]
    exact hr.resolve_left hc.ne'
  · simp only [Complex.zero_im]
    exact hi.resolve_left hb.ne'

theorem isOpen_isRegularElement (hh : R.IsCartanSubalgebra 𝔥) :
    IsOpen {x : 𝔥 | R.IsRegularElement 𝔥 x} := by
  have he : {x : 𝔥 | R.IsRegularElement 𝔥 x} =
      ⋂ α ∈ {α | R.IsCartanRoot 𝔥 α}, {x : 𝔥 | α x ≠ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, IsRegularElement]
    rfl
  rw [he]
  exact (finite_cartanRoots hh).isOpen_biInter fun α _ =>
    isOpen_ne_fun α.continuous_of_finiteDimensional continuous_const

theorem ae_isRegularElement (hh : R.IsCartanSubalgebra 𝔥) [MeasurableSpace 𝔥] [BorelSpace 𝔥]
    (ν : Measure 𝔥) [ν.IsAddHaarMeasure] : ∀ᵐ x ∂ν, R.IsRegularElement 𝔥 x := by
  apply (ae_ball_iff (finite_cartanRoots hh).countable (p := fun x α _ => α x ≠ 0)).mpr
  intro α hα
  rw [ae_iff]
  simp only [not_not]
  exact ν.addHaar_submodule (LinearMap.ker α) (mt LinearMap.ker_eq_top.mp hα.1)

/-- A uniformly supported sequence tending to zero with all derivatives on
the regular cone gives a quadratic error of order equal to the Lie rank. -/
theorem isQuadraticError_cartan (hh : R.IsThetaStableCartan 𝔥)
    [MeasurableSpace 𝔥] [BorelSpace 𝔥] (ν : Measure 𝔥) [ν.IsAddHaarMeasure]
    (a : ℕ → 𝔥 → ℂ) (r : ℝ) (hr : 0 < r) (hs : ∀ k x, r ≤ ‖x‖ → a k x = 0)
    (ha : ∀ k, ContDiffOn ℝ ∞ (a k) {x : 𝔥 | R.IsRegularElement 𝔥 x})
    (hl : ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ j ≤ N, ∀ x : 𝔥, R.IsRegularElement 𝔥 x → ‖iteratedFDeriv ℝ j (a k) x‖ ≤ ε) :
    IsQuadraticError.{u} (LieAlgebra.rank ℝ R.lieAlgebra)
      (fun k => quadraticIntegral ν (R.compactCartanPhase 𝔥) (a k)) := by
  exact ⟨𝔥, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ν,
    inferInstance, R.compactCartanPhase 𝔥, cartanPhaseInvolution hh,
    {x : 𝔥 | R.IsRegularElement 𝔥 x}, r, a, R.finrank_cartan_eq_rank hh.1,
    R.compactCartanPhase_symm 𝔥, cartanPhaseInvolution_sq hh, cartanPhaseInvolution_adjoint hh,
    cartanPhaseInvolution_pos hh, isOpen_isRegularElement hh.1, ae_isRegularElement hh.1 ν,
    fun _ hx => isRegularElement_dilate hh hx, hr, hs, ha, hl, fun _ _ _ => rfl⟩

end Langlands.RealReductive.RealReductiveGroup
