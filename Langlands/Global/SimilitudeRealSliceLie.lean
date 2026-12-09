import Langlands.BaseChange.FiniteAlgebraAnalyticNorm
import Langlands.Geometry.Manifold.LinearLieGroup.ClosedSubgroupImmersion
import Langlands.Global.UnitarySimilitudeInnerTwistCovolumeStatement
import Langlands.Representation.RealReductive.LieAlgebra

/-! # The real similitude slice as a linear Lie group -/

noncomputable section

open Function Langlands.LinearLieGroup NormedSpace Set Topology
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B]

local notation "BR" => (ℝ ⊗[ℚ] B)

/-- The unit of the real algebra underlying a real similitude of multiplier `±1`. -/
def realSliceUnit (σ : AlgebraInvolution ℚ B) : σ.realSlice →* BRˣ :=
  (σ.baseChange ℝ).underlyingUnit.comp σ.realSlice.subtype

/-- The range of the real slice in the units of the real algebra. -/
def realSliceUnits (σ : AlgebraInvolution ℚ B) : Subgroup BRˣ := σ.realSliceUnit.range

/-- The norm of a unit in the real slice is either `1` or `-1`, and each such unit
comes from the real slice. -/
theorem mem_realSliceUnits_iff (σ : AlgebraInvolution ℚ B) (u : BRˣ) :
    u ∈ σ.realSliceUnits ↔
      (u : BR) * σ.baseChange ℝ (u : BR) = 1 ∨ (u : BR) * σ.baseChange ℝ (u : BR) = -1 := by
  let τ := σ.baseChange ℝ
  constructor
  · rintro ⟨g, rfl⟩
    let c := Points.multiplier σ ℝ g.val
    have hc : c ^ 2 = 1 := g.property
    have hc' : (c : ℝ) ^ 2 = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hc
    have hnorm := (τ.mem_similitudes_iff g.val.val).mp g.val.property
    change (σ.realSliceUnit g : BR) * τ (σ.realSliceUnit g : BR) = algebraMap ℝ BR (c : ℝ)
      at hnorm
    rw [hnorm]
    rcases (sq_eq_one_iff.mp hc') with h | h
    · left
      rw [h, _root_.map_one]
    · right
      rw [h, _root_.map_neg, _root_.map_one]
  · intro hn
    obtain ⟨c, hc, hnorm⟩ : ∃ c : ℝˣ, c ^ 2 = 1 ∧
        (u : BR) * τ (u : BR) = algebraMap ℝ BR (c : ℝ) := by
      rcases hn with h | h
      · exact ⟨1, one_pow _, by simpa only [Units.val_one, _root_.map_one] using h⟩
      · exact ⟨-1, by simp,
          by simpa only [Units.val_neg, Units.val_one, _root_.map_neg, _root_.map_one] using h⟩
    let g : σ.Points ℝ := ⟨(u, c), (τ.mem_similitudes_iff (u, c)).mpr hnorm⟩
    exact ⟨⟨g, hc⟩, rfl⟩

variable [Module.Finite ℚ B] [Nontrivial B]

private local instance : TopologicalSpace BR := moduleTopology ℝ BR
private local instance : IsModuleTopology ℝ BR := ⟨rfl⟩
private local instance : NormedRing BR := BaseChange.finiteAlgebraNormedRing ℝ BR
private local instance : NormedAlgebra ℝ BR := BaseChange.finiteAlgebraNormedAlgebra ℝ BR
private local instance : CompleteSpace BR := FiniteDimensional.complete ℝ BR

omit [Nontrivial B] in
private theorem isClosed_realSliceUnits (σ : AlgebraInvolution ℚ B) :
    IsClosed (σ.realSliceUnits : Set BRˣ) := by
  let norm : BRˣ → BR := fun u => (u : BR) * σ.baseChange ℝ (u : BR)
  have hn : Continuous norm := Units.continuous_val.mul
    ((σ.baseChange ℝ).linear.continuous_of_finiteDimensional.comp Units.continuous_val)
  have he : (σ.realSliceUnits : Set BRˣ) = {u | norm u = 1} ∪ {u | norm u = -1} :=
    Set.ext (σ.mem_realSliceUnits_iff)
  rw [he]
  exact (isClosed_eq hn continuous_const).union (isClosed_eq hn continuous_const)

private theorem isClosedEmbedding_realSliceUnit (σ : AlgebraInvolution ℚ B) :
    IsClosedEmbedding σ.realSliceUnit := by
  let norm : BRˣ → BR := fun u => (u : BR) * σ.baseChange ℝ (u : BR)
  have hn : Continuous norm := Units.continuous_val.mul
    ((σ.baseChange ℝ).linear.continuous_of_finiteDimensional.comp Units.continuous_val)
  let scalar : ℝˣ → BR := fun c => algebraMap ℝ BR (c : ℝ)
  have hs : IsEmbedding scalar :=
    ((Algebra.linearMap ℝ BR).isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.mpr (algebraMap ℝ BR).injective)).isEmbedding.comp
        Units.isOpenEmbedding_val.isEmbedding
  have hg : (fun u : BRˣ => (u, norm u)) ∘ σ.realSliceUnit =
      Prod.map id scalar ∘ ((Subtype.val : σ.Points ℝ → BRˣ × ℝˣ) ∘
        (Subtype.val : σ.realSlice → σ.Points ℝ)) := by
    funext g
    exact Prod.ext rfl (((σ.baseChange ℝ).mem_similitudes_iff g.val.val).mp g.val.property)
  refine ⟨(IsEmbedding.of_comp_iff (isEmbedding_graph hn)).mp ?_, σ.isClosed_realSliceUnits⟩
  rw [hg]
  exact (IsEmbedding.id.prodMap hs).comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)

/-- Forgetting the multiplier identifies the real slice topologically with its unit image. -/
def realSliceUnitsEquiv (σ : AlgebraInvolution ℚ B) : σ.realSlice ≃ₜ* σ.realSliceUnits :=
  rangeHomeomorph σ.isClosedEmbedding_realSliceUnit

@[simp]
theorem coe_realSliceUnitsEquiv (σ : AlgebraInvolution ℚ B) (g : σ.realSlice) :
    (σ.realSliceUnitsEquiv g : BRˣ) = σ.realSliceUnit g := rfl

/-- The exponential Lie algebra of the real slice is the subspace of skew elements. -/
theorem isExpLieAlgebra_realSliceUnits (σ : AlgebraInvolution ℚ B) :
    IsExpLieAlgebra σ.realSliceUnits σ.realSkew := by
  let τ := σ.baseChange ℝ
  have hτ : Continuous τ := τ.linear.continuous_of_finiteDimensional
  let norm : BR → BR := fun x => exp x * τ (exp x)
  have hexp : Continuous (exp : BR → BR) :=
    continuous_iff_continuousAt.mpr fun x => (exp_analytic (𝕂 := ℝ) x).continuousAt
  have hn : Continuous norm := hexp.mul (hτ.comp hexp)
  have hn₀ : norm 0 ≠ -1 := by
    have h : (1 : BR) ≠ -1 := by
      refine fun he => (by norm_num : (1 : ℝ) ≠ -1) ((algebraMap ℝ BR).injective ?_)
      simpa only [_root_.map_one, _root_.map_neg] using he
    simpa [norm, τ] using h
  refine ⟨fun x hx => ?_, ?_⟩
  · apply (σ.mem_realSliceUnits_iff _).mpr
    left
    change τ x = -x at hx
    rw [coe_expUnit, Langlands.RealReductive.involution_apply_exp, hx]
    exact (expUnit BR x).val_inv
  · let e := expPartialHomeomorph BR
    let U := e.source ∩ τ ⁻¹' e.source ∩ Neg.neg ⁻¹' e.source ∩ {x | norm x ≠ -1}
    refine ⟨U, ?_, ?_, fun _ hx => hx.1.1.1, ?_⟩
    · exact (((e.open_source.inter (e.open_source.preimage hτ)).inter
        (e.open_source.preimage continuous_neg)).inter
          (isClosed_eq hn continuous_const).isOpen_compl)
    · have h₀ : (0 : BR) ∈ e.source := zero_mem_expPartialHomeomorph_source BR
      exact ⟨⟨⟨h₀, by simpa [τ] using h₀⟩, by simpa using h₀⟩, hn₀⟩
    · rintro x ⟨⟨⟨_, hτx⟩, hnx⟩, hn'⟩ hx
      obtain h | h := (σ.mem_realSliceUnits_iff _).mp hx
      · change exp x * τ (exp x) = 1 at h
        have he : exp (τ x) = exp (-x) := by
          rw [← Langlands.RealReductive.involution_apply_exp]
          calc
            τ (exp x) = (exp (-x) * exp x) * τ (exp x) := by
              rw [show exp (-x) * exp x = 1 from (expUnit BR x).inv_val, one_mul]
            _ = exp (-x) := by rw [mul_assoc, h, mul_one]
        exact e.injOn hτx hnx he
      · exact (hn' h).elim

end Langlands.Shimura.AlgebraInvolution
