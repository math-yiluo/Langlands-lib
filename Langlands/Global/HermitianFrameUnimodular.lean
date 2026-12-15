import Langlands.Global.HermitianOrbitMass
import Langlands.Global.OrbitModularCharacter
import Langlands.Global.HermitianFrameGeneration

/-! # Unimodularity from the two distinguished frame stabilizers -/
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
private local instance : T2Space Af := t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology
local notation "H" => adelicFrameUnitary σ a
open LeftCosetSpace

variable [IsSimpleRing B] (i : rationalLevels σ)
local notation "P" => unitaryFrameProjection σ a i
local notation "T" => adelicUnitaryAction σ a
local notation "v₀" => frameDiagonal (Subtype.val (frameRepresentative σ a i))
local notation "K" => adelicFrameStabilizer σ a i
variable {r d : ℕ} (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
    {dx : Measure (ℝ ⊗[ℚ] B)} {dw : Measure σ.realSkew} {dy : Measure (ℝ ⊗[ℚ] B)ˣ}
    {ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B))}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]

variable (h : IsNormalizedFrameFamily σ a c b dx dw dy ν) (ha : IsUnit (a : B))
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
local notation "ξ" => adelicFrameFiber σ a dx dw dy ν
include h ha hσ hdiv

theorem IsNormalizedFrameFamily.action_preserves_fiber (g : H) :
    MeasurePreserving (T g) (ξ i) (ξ i) :=
  h.measurePreserving b σ a dx dw dy ν c (realUnitaryAction σ a g) (finiteUnitaryAction σ a g)
    (adelicUnitaryAction_isometry σ a g).1 (adelicUnitaryAction_isometry σ a g).2 ha hσ hdiv i

theorem IsNormalizedFrameFamily.stabilizer_le_ker_modular
    (hf : HasFiniteFrameStabilizerVolume σ a i) :
    K ≤ (modularCharacter : H →* _).ker := by
  let : SecondCountableTopology H := inferInstance
  let : SecondCountableTopology K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hK : LocallyCompactSpace K := (isClosed_adelicFrameStabilizer σ a i).locallyCompactSpace
  obtain ⟨κ,v,hκ,hv⟩ := hf
  have := hv.rightInvariant _ (isDiscrete_rationalFrameStabilizer σ a i) κ
  have := h.finite_fiber b σ a dx dw dy ν c ha hσ hdiv i
  intro k hk
  refine modularCharacter_stabilizer (K).subtype κ (ξ i) P (NeZero.ne _)
    (h.adelic_ne_zero σ a c b hσ hdiv i) continuous_subtype_val Subtype.val_injective
    (continuous_adelicUnitaryAction σ a v₀) (h.ae_adelicFrameOrbit σ a c b ha hσ hdiv i)
    (unitaryFrameProjection_coset σ a i) (unitaryFrameProjection_fiber σ a i) ?_ ⟨k,hk⟩
  exact fun g => ⟨T g, h.action_preserves_fiber σ a i c b ha hσ hdiv g,
    fun y => unitaryFrameProjection_mul σ a i y g⟩

/-- Join of the stabilizers of the two distinguished representatives. -/
def frameStabilizerJoin : Subgroup H :=
  adelicFrameStabilizer σ a 0 ⊔ adelicFrameStabilizer σ a a
local notation "J" => frameStabilizerJoin σ a
local notation "S₁" => frameFixerClosure (σ.baseChange ℝ) (realLevel σ a)
local notation "S₂" => frameFixerClosure (σ.baseChange Af) (finiteLevel σ a)

omit h hσ hdiv in
private theorem pair_mem_join (u : extendedFrameUnitary σ a ℝ) (v : extendedFrameUnitary σ a Af)
    (hu : u ∈ S₁) (hv : v ∈ S₂) : (u,v) ∈ J := by
  have H₁ : S₁ ≤ (J).comap (MonoidHom.inl _ _) := by
    rw [frameFixerClosure, Subgroup.closure_le]
    intro g hg
    change (g,1) ∈ J
    rcases hg with hg|hg
    · apply (show adelicFrameStabilizer σ a a ≤ J from le_sup_right)
      change T (g,1) (frameDiagonal (frameRepresentative σ a a).val) = (frameDiagonal (frameRepresentative σ a a).val)
      rw [frameRepresentative_coeff]
      refine Prod.ext ?_ rfl
      change g.val.symm (frameExtension ℝ ((1,0,0) : B × B × B)) = (frameExtension ℝ ((1,0,0) : B × B × B))
      rw [LinearEquiv.symm_apply_eq]
      simpa [frameExtension, ← Algebra.TensorProduct.one_def] using hg.symm
    · apply (show adelicFrameStabilizer σ a 0 ≤ J from le_sup_left)
      change T (g,1) (frameDiagonal (frameRepresentative σ a 0).val) = (frameDiagonal (frameRepresentative σ a 0).val)
      rw [frameRepresentative_zero σ a ha]
      refine Prod.ext ?_ rfl
      change g.val.symm (frameExtension ℝ ((0,1,0) : B × B × B)) = (frameExtension ℝ ((0,1,0) : B × B × B))
      rw [LinearEquiv.symm_apply_eq]
      simpa [frameExtension, ← Algebra.TensorProduct.one_def] using hg.symm
  have H₂ : S₂ ≤ (J).comap (MonoidHom.inr _ _) := by
    rw [frameFixerClosure, Subgroup.closure_le]
    intro g hg
    change (1,g) ∈ J
    rcases hg with hg|hg
    · apply (show adelicFrameStabilizer σ a a ≤ J from le_sup_right)
      change T (1,g) (frameDiagonal (frameRepresentative σ a a).val) = (frameDiagonal (frameRepresentative σ a a).val)
      rw [frameRepresentative_coeff]
      refine Prod.ext rfl ?_
      change g.val.symm (frameExtension Af ((1,0,0) : B × B × B)) = (frameExtension Af ((1,0,0) : B × B × B))
      rw [LinearEquiv.symm_apply_eq]
      simpa [frameExtension, ← Algebra.TensorProduct.one_def] using hg.symm
    · apply (show adelicFrameStabilizer σ a 0 ≤ J from le_sup_left)
      change T (1,g) (frameDiagonal (frameRepresentative σ a 0).val) = (frameDiagonal (frameRepresentative σ a 0).val)
      rw [frameRepresentative_zero σ a ha]
      refine Prod.ext rfl ?_
      change g.val.symm (frameExtension Af ((0,1,0) : B × B × B)) = (frameExtension Af ((0,1,0) : B × B × B))
      rw [LinearEquiv.symm_apply_eq]
      simpa [frameExtension, ← Algebra.TensorProduct.one_def] using hg.symm
  have h1 : (u,1) ∈ J := H₁ hu
  have h2 : (1,v) ∈ J := H₂ hv
  simpa using (J).mul_mem h1 h2

private theorem ae_join_orbit : ∀ᵐ p ∂ξ 0, ∃ g : H, g ∈ J ∧ unitaryFrameProjection σ a 0 g = p := by
  obtain ⟨t,ht,hc⟩ := exists_skew_baseChange_unit σ hσ hdiv Af
  have hu : IsUnit (finiteLevel σ a) := ha.map
    (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf)
  have he : σ.baseChange Af (finiteLevel σ a) = finiteLevel σ a := by
    rw [finiteLevel,AlgebraInvolution.baseChange_tmul,sub_eq_zero.mp a.property]
    rfl
  have hr : σ.baseChange ℝ (realLevel σ a) = realLevel σ a := by
    rw [realLevel,AlgebraInvolution.baseChange_tmul,sub_eq_zero.mp a.property]
    rfl
  unfold adelicFrameFiber
  filter_upwards [(quasiMeasurePreserving_fst (ν := ν 0)).ae (ae_frameMeasure σ a dx dw dy 0),
    (quasiMeasurePreserving_snd (μ := frameMeasure σ a dx dw dy 0)).ae
      ((h.ae_level σ a c b 0).and (h.ae_isCoprime_pair_det σ a c b ha hσ hdiv 0))]
    with p hp hq
  have h0 : realLevel σ 0 = 0 := TensorProduct.tmul_zero _ _
  have h0' : finiteLevel σ 0 = 0 := TensorProduct.tmul_zero _ _
  obtain ⟨u,hU,hup⟩ := exists_frameFixerClosure_of_middle _ _ hr p.1 (hp.1.trans h0) hp.2
  obtain ⟨k,hK,hk⟩ := exists_frameFixerClosure_middle _ _ he hu t ht hc p.2 hq.2
  obtain ⟨v,hV,hvp⟩ := exists_frameFixerClosure_of_middle _ _ he (k.val p.2)
    ((k.property p.2 p.2).trans (hq.1.trans h0')) hk
  refine ⟨(u,v*k),pair_mem_join σ a ha u (v*k) hU ((S₂).mul_mem hV hK),?_⟩
  unfold unitaryFrameProjection frameOrbitProjection
  rw [frameRepresentative_zero σ a ha]
  have hx (R : Type) [CommRing R] [Algebra ℚ R] :
      frameExtension R ((0,1,0) : B × B × B) = (0,1,0) := by
    simp [frameExtension, ← Algebra.TensorProduct.one_def]
  change (u.val.symm (frameExtension ℝ ((0,1,0) : B × B × B)),k.val.symm (v.val.symm (frameExtension Af ((0,1,0) : B × B × B)))) = p
  rw [hx,hx,hup,hvp,LinearEquiv.symm_apply_apply]

theorem IsNormalizedFrameFamily.frameStabilizerJoin_eq_top : J = ⊤ := by
  have hn : NeZero (ξ 0) := ⟨h.adelic_ne_zero σ a c b hσ hdiv 0⟩
  have hr := ae_join_orbit σ a c b h ha hσ hdiv
  apply top_unique
  intro g _
  have ht := h.action_preserves_fiber σ a 0 c b ha hσ hdiv g
  obtain ⟨p,⟨x,hx,hxp⟩,y,hy,hyp⟩ := (hr.and (ht.quasiMeasurePreserving.ae hr)).exists
  obtain ⟨k,hk⟩ := unitaryFrameProjection_fiber σ a 0 (x*g) y
    (by rw [unitaryFrameProjection_mul,hxp]; exact hyp.symm)
  have hK : k.val ∈ J := (show adelicFrameStabilizer σ a 0 ≤ J from le_sup_left) k.property
  have he : x*g ∈ J := hk.symm ▸ (J).mul_mem hK hy
  simpa using (J).mul_mem ((J).inv_mem hx) he

/-- Finite covolume in both distinguished stabilizers implies unimodularity. -/
theorem IsNormalizedFrameFamily.frame_rightInvariant
    (h₀ : HasFiniteFrameStabilizerVolume σ a 0) (h₁ : HasFiniteFrameStabilizerVolume σ a a)
    (μ : Measure H) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  have he : J ≤ (modularCharacter : H →* _).ker := sup_le
    (h.stabilizer_le_ker_modular σ a 0 c b ha hσ hdiv h₀)
    (h.stabilizer_le_ker_modular σ a a c b ha hσ hdiv h₁)
  rw [h.frameStabilizerJoin_eq_top σ a c b ha hσ hdiv] at he
  exact Langlands.ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
    (fun g : H => he (Subgroup.mem_top g)) μ

end Langlands.Global.WeilSiegel
