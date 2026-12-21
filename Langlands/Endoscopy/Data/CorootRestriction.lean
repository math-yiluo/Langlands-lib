import Langlands.Endoscopy.Data.TorusElement
import Langlands.Endoscopy.TransferFactor.Invariant
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.GroupScheme.Torus.LatticeGaloisContinuityProof

/-! # The endoscopic point on the dual of the preimage torus -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy

open LocalDuality TransferFactor

universe u v

variable (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

/-- The whole action on geometric cocharacters is locally constant for the Krull topology. -/
theorem LocalDuality.isLocallyConstant_torusAction
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp) :
    IsLocallyConstant (torusAction F K T) := by
  obtain ⟨M, hM, hfix⟩ := torusLatticeGaloisContinuity F K T
    (AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure T hT)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have ho : IsOpen {τ : K ≃ₐ[F] K | σ⁻¹ * τ ∈ M.fixingSubgroup} :=
    M.fixingSubgroup_isOpen.preimage (continuous_const.mul continuous_id)
  filter_upwards [ho.mem_nhds (show σ⁻¹ * σ ∈ M.fixingSubgroup by simp)] with τ hτ
  have h : torusAction F K T (σ⁻¹ * τ) = 1 :=
    (hfix _ ((M.mem_fixingSubgroup_iff _).mp hτ)).2
  calc
    torusAction F K T τ = torusAction F K T (σ * (σ⁻¹ * τ)) := by rw [mul_inv_cancel_left]
    _ = torusAction F K T σ := by rw [map_mul, h, mul_one]

namespace Data.DualTorusEmbedding

open Parameter

variable {W : Type v} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {b : W → ComplexGL L.n} {D : EndoscopicDatum L b}
  {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)
  (e : DualTorusEmbedding D (a.lattice K)) (hz : ∀ y, e.KillsCenter (a.corootMap K y))
  (q : W →* (K ≃ₐ[F] K)) (hq : DenseRange q)
  (he : ∀ w, e.Realizes w (torusAction F K a.torus (q w)⁻¹).toAddMonoidHom)

/-- Restriction of the endoscopic element to the cocharacters of the actual preimage
of the maximal torus in the simply connected cover of the derived group. -/
def fixedScRestriction : fixedDual (torusAction F K a.scTorus) :=
  e.fixedRestriction (torusAction F K a.torus) (torusAction F K a.scTorus)
    (a.corootMap K).toAddMonoidHom (fun σ y => (a.corootMap_galois K σ y).symm)
    hz q hq he (fun y =>
      ((isLocallyConstant_torusAction F K a.scTorus a.scPreimage_isTorus).comp
        (fun f => e.sT (ofAdd (a.corootMap K (f y))))).continuous)

theorem fixedScRestriction_val :
    (e.fixedScRestriction F K a hz q hq he).val = scRestriction F K a e.sT := rfl

section Pairing

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (γG : affinePoints G (CommAlgCat.of F F))
  (γT : affinePoints a.torus.toGrp (CommAlgCat.of F F))

/-- In the ordinary quasi-split formula for `Δ_III₁` the fixed dual point is forced. -/
theorem isDeltaIIIOneValue_iff (v : ℂˣ) :
    IsDeltaIIIOneValue F K a γG γT e.sT v ↔
      ∃ c : TorusH1 F K a.scTorus, IsInvariantClass F K a γG γT c ∧
        HasTorusValue F K a.scTorus (e.fixedScRestriction F K a hz q hq he) c v⁻¹ := by
  constructor
  · rintro ⟨c, κ, hc, hκ, hv⟩
    have hk : κ = e.fixedScRestriction F K a hz q hq he := Subtype.ext hκ
    exact ⟨c, hc, hk ▸ hv⟩
  · rintro ⟨c, hc, hv⟩
    exact ⟨c, _, hc, rfl, hv⟩

include hz hq he in
/-- Existence of the matching invariant class suffices for the existence of `Δ_III₁`. -/
theorem exists_isDeltaIIIOneValue_iff :
    (∃ v, IsDeltaIIIOneValue F K a γG γT e.sT v) ↔
      ∃ c, IsInvariantClass F K a γG γT c := by
  constructor
  · rintro ⟨_, c, _, hc, -⟩
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    exact exists_isDeltaIIIOneValue F K a γG γT e.sT c hc
      (e.fixedScRestriction F K a hz q hq he) rfl

end Pairing
end Data.DualTorusEmbedding
end Langlands.Endoscopy
