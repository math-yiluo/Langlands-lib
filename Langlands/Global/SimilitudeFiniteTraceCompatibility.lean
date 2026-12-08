import Langlands.Global.SimilitudeCongruenceVolumeOrderIndependenceStatement
import Langlands.Global.SimilitudeTraceGramTransport

/-! # Trace compatibility from finite adelic transport -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Global

variable {B : Type} [Ring B] [Algebra ℚ B]

local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B

private local instance : TopologicalSpace Bf := moduleTopology Af Bf
attribute [local instance] finiteAdelicBorel
private local instance (σ : AlgebraInvolution ℚ B) : BorelSpace σ.FiniteAdelicPoints := ⟨rfl⟩

private theorem continuous_finiteAdelicSimilitudesEquiv (σ σ' : AlgebraInvolution ℚ B)
    (e : Bf ≃ₐ[Af] Bf) (he : ∀ x, e (σ'.baseChange Af x) = σ.baseChange Af (e x)) :
    Continuous (similitudesEquiv (σ'.baseChange Af) (σ.baseChange Af) e he :
      σ'.FiniteAdelicPoints → σ.FiniteAdelicPoints) := by
  let : ContinuousAdd Bf := IsModuleTopology.toContinuousAdd Af Bf
  have h : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  exact (((h.units_map e.toMonoidHom).comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _

/-- The continuous isomorphism of finite similitude groups induced by an
involution-intertwining finite adelic algebra equivalence. -/
def finiteAdelicSimilitudesEquiv (σ σ' : AlgebraInvolution ℚ B)
    (e : Bf ≃ₐ[Af] Bf) (he : ∀ x, e (σ'.baseChange Af x) = σ.baseChange Af (e x)) :
    σ'.FiniteAdelicPoints ≃ₜ* σ.FiniteAdelicPoints where
  toMulEquiv := similitudesEquiv (σ'.baseChange Af) (σ.baseChange Af) e he
  continuous_toFun := continuous_finiteAdelicSimilitudesEquiv σ σ' e he
  continuous_invFun := continuous_finiteAdelicSimilitudesEquiv σ' σ e.symm
    (equiv_symm_involution (σ'.baseChange Af) (σ.baseChange Af) e he)

private theorem isClosed_congruencePoints [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
    (Λ : Subring B) (N : ℕ) : IsClosed (σ.congruencePoints Λ N) := by
  let : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
  have hu : Continuous ((σ.baseChange Af).underlyingUnit : σ.FiniteAdelicPoints → Bfˣ) :=
    continuous_fst.comp continuous_subtype_val
  have hL : IsClosed (finiteAdelicClosure (scaledLattice Λ N : Set B)) := isClosed_closure
  exact (hL.preimage ((Units.continuous_val.comp hu).sub continuous_const)).inter
    (hL.preimage ((Units.continuous_coe_inv.comp hu).sub continuous_const))

theorem measure_congruencePoints_map_finiteAdelicSimilitudesEquiv [Module.Finite ℚ B]
    (σ σ' : AlgebraInvolution ℚ B) (e : Bf ≃ₐ[Af] Bf)
    (he : ∀ x, e (σ'.baseChange Af x) = σ.baseChange Af (e x))
    (μf : Measure σ.FiniteAdelicPoints)
    (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    (N : ℕ) :
    (μf.map (finiteAdelicSimilitudesEquiv σ σ' e he).symm) (σ'.congruencePoints Λ N) =
      μf (σ.congruencePoints (transportedOrder e Λ) N) := by
  let f := finiteAdelicSimilitudesEquiv σ σ' e he
  have hf : Measurable (f.symm : σ.FiniteAdelicPoints → σ'.FiniteAdelicPoints) :=
    f.symm.continuous.measurable
  change (μf.map (f.symm : σ.FiniteAdelicPoints → σ'.FiniteAdelicPoints))
    (σ'.congruencePoints Λ N) = _
  rw [Measure.map_apply hf (isClosed_congruencePoints σ' Λ N).measurableSet,
    ← congruencePoints_image_transportedOrder σ σ' e he Λ hfg hspan]
  exact congrArg μf (f.toEquiv.image_eq_preimage_symm _).symm

end Langlands.Shimura.AlgebraInvolution

namespace Langlands.Global

open Langlands.Shimura Langlands.Shimura.AlgebraInvolution

attribute [local instance] finiteAdelicBorel

local notation "Af" => FiniteAdeles ℚ

/-- Common real trace density and transported finite Haar measure give the
compatibility for covolumes once finite congruence volumes are order independent. -/
theorem AreTraceCompatible.of_finiteAdelic_transport
    (horders : SimilitudeCongruenceVolumeOrderIndependenceStatement)
    {B : Type} [Ring B] [Nontrivial B] [Algebra ℚ B] [Module.Finite ℚ B]
    (σ σ' : AlgebraInvolution ℚ B) (e : (Af ⊗[ℚ] B) ≃ₐ[Af] (Af ⊗[ℚ] B))
    (he : ∀ x, e (σ'.baseChange Af x) = σ.baseChange Af (e x))
    {m : Measure σ.SlicePoints} {m' : Measure σ'.SlicePoints}
    {μ₁ : Measure σ.realSlice} {μ₁' : Measure σ'.realSlice}
    {μf : Measure σ.FiniteAdelicPoints} {μf' : Measure σ'.FiniteAdelicPoints}
    {c : ℝ} (hm : σ.IsSliceProductHaar μ₁ μf m) (hm' : σ'.IsSliceProductHaar μ₁' μf' m')
    (hμ₁ : σ.HasSliceTraceDensity μ₁ c) (hμ₁' : σ'.HasSliceTraceDensity μ₁' c)
    (hμf : μf' = μf.map (finiteAdelicSimilitudesEquiv σ σ' e he).symm) :
    AreTraceCompatible σ σ' m m' := by
  let Λ := (PEL.integralOrder B σ).toSubring
  have hΛ : σ.IsStableOrder Λ := integralOrder_isStableOrder σ
  let Λb := transportedOrder e Λ
  have ⟨hbfg, hbspan, _⟩ := transportedOrder_lattice e Λ hΛ.fg hΛ.span
  obtain ⟨N₀, hN₀, hlevel⟩ := horders B σ μf hm.finite_haar Λ Λb hΛ.fg hΛ.span hbfg hbspan
  refine ⟨μ₁, μf, μ₁', μf', c, hm, hm', hμ₁, hμ₁', Λ, hΛ, N₀, hN₀, ?_⟩
  intro N hN hdiv b b'
  let L := σ.congruenceLieLattice Λb N
  let : Module.Finite ℤ L := Module.Finite.of_fg (congruenceLieLattice_fg σ _ hbfg hbspan hN)
  let : Module.IsTorsionFree ℤ B := Module.IsTorsionFree.trans_faithfulSMul ℤ ℚ B
  let b₀ := Module.finBasis ℤ L
  have hgram := abs_traceGramDet_eq_transportedOrder σ σ' e he Λ hΛ.fg hΛ.span hN b₀ b'
  have hgram' := congrArg (fun q : ℚ => ENNReal.ofReal (q : ℝ)) hgram
  simp only [Rat.cast_abs] at hgram'
  rw [hμf, measure_congruencePoints_map_finiteAdelicSimilitudesEquiv σ σ' e he μf Λ hΛ.fg hΛ.span,
    hgram']
  exact hlevel N hN hdiv b b₀

end Langlands.Global
