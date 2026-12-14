import Langlands.Global.HermitianFrameShear
import Langlands.Global.HermitianUnitaryAction
import Langlands.Global.HermitianPairProjection
import Langlands.Global.HermitianPlaneSection

/-! # Conullness of the adelic orbit on every rational Hermitian level -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 950000

open MeasureTheory MeasureTheory.Measure Module Set Langlands.Shimura
open scoped TensorProduct ENNReal Pointwise

namespace Langlands.Global.WeilSiegel

variable {B : Type} [Ring B] [Algebra ℚ B]
    (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
variable [Module.Finite ℚ B]
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩

/-- Orbit map at the diagonal representative for the actual adelic isometry group. -/
def unitaryFrameProjection [Nontrivial B] (i : rationalLevels σ) : adelicFrameUnitary σ a → Z :=
  frameOrbitProjection σ a (adelicUnitaryAction σ a) i

variable [IsSimpleRing B] {r d : ℕ} (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
    {dx : Measure (ℝ ⊗[ℚ] B)} {dw : Measure σ.realSkew} {dy : Measure (ℝ ⊗[ℚ] B)ˣ}
    {ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B))}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]

/-- Almost every finite frame at a rational level lies in the orbit of the
chosen rational representative, including at the zero level. -/
theorem IsNormalizedFrameFamily.ae_finiteFrameOrbit
    (h : IsNormalizedFrameFamily σ a c b dx dw dy ν) (ha : IsUnit (a : B))
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u) (i : rationalLevels σ) :
    ∀ᵐ p ∂ν i, ∃ g : extendedFrameUnitary σ a Af,
      g.val.symm (frameExtension Af (frameRepresentative σ a i).val) = p := by
  obtain ⟨t,ht,hc⟩ := exists_skew_baseChange_unit σ hσ hdiv Af
  have hu : IsUnit (finiteLevel σ a) := ha.map
    (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf)
  have he : σ.baseChange Af (finiteLevel σ a) = finiteLevel σ a := by
    rw [finiteLevel,AlgebraInvolution.baseChange_tmul,sub_eq_zero.mp a.property]
    rfl
  filter_upwards [h.ae_level σ a c b i, h.ae_isCoprime_pair_det σ a c b ha hσ hdiv i]
    with p hp hd
  obtain ⟨k,hk⟩ := exists_frameUnitary_middle (σ.baseChange Af) (finiteLevel σ a)
    he hu t ht hc p hd
  obtain ⟨g,hg⟩ := exists_extendedFrameUnitary_of_middle σ a ha hdiv i Af (k.val p)
    ((k.property p p).trans hp) hk
  change extendedFrameUnitary σ a Af at k
  refine ⟨g * k, ?_⟩
  change k.val.symm (g.val.symm (frameExtension Af (frameRepresentative σ a i).val)) = p
  rw [hg,LinearEquiv.symm_apply_apply]

/-- The conull orbit condition for the inverse evaluation action. -/
theorem IsNormalizedFrameFamily.ae_adelicFrameOrbit
    (h : IsNormalizedFrameFamily σ a c b dx dw dy ν) (ha : IsUnit (a : B))
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u) (i : rationalLevels σ) :
    ∀ᵐ p ∂adelicFrameFiber σ a dx dw dy ν i,
      p ∈ range (unitaryFrameProjection σ a i) := by
  unfold adelicFrameFiber
  have hr := ae_realFrameOrbit σ a ha hdiv i dx dw dy
  have hf := h.ae_finiteFrameOrbit σ a c b ha hσ hdiv i
  filter_upwards [(quasiMeasurePreserving_fst (ν := ν i)).ae hr,
    (quasiMeasurePreserving_snd (μ := frameMeasure σ a dx dw dy i)).ae hf] with p hp hq
  obtain ⟨g,hg⟩ := hp
  obtain ⟨k,hk⟩ := hq
  exact ⟨(g,k),Prod.ext hg hk⟩

end Langlands.Global.WeilSiegel
