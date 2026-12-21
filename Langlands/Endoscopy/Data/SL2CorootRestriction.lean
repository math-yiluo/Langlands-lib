import Langlands.Endoscopy.Data.CorootRestriction
import Langlands.Endoscopy.Data.SL2TorusElement
import Langlands.Endoscopy.Data.TorusTransport
import Langlands.GroupScheme.Torus.WeilRestrictionNormOne

/-! # The SL₂ torus sign in the pairing on the simply connected cover -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Langlands.Endoscopy.Data.SL2EllipticTorus

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative
open LocalDuality TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u v

variable (F E K : Type u) [Field F] [CharZero F] [Field E] [Field K] [Algebra F E]
  [Algebra F K] [FiniteDimensional F E] [IsSepClosure F K]
  (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K)
  {W : Type v} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  (q : W →ₜ* (K ≃ₐ[F] K)) (hq : DenseRange q)
  {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)

local notation "H" => WeilGm.normOneCommGroupScheme (CommRingCat.of F) E
local notation "κ" => quadraticKappa F E K h₂ τ
local notation "eτ" => quadraticDualTorus F E K h₂ τ q hq

variable (i : a.torus ≅ WeilGm.normOneCommGroupScheme (CommRingCat.of F) E)

/-- Write the matrix dual embedding in the coordinates of the given maximal torus. -/
def quadraticMatchedTorus : DualTorusEmbedding (quadraticDatum τ q hq h₂) (a.lattice K) :=
  DualTorusEmbedding.ofIso F K (eτ) i

local notation "eT" => quadraticMatchedTorus F E K h₂ τ q hq a i

theorem quadraticMatchedTorus_sT : (eT).sT = torusDualMap F K i.hom (κ).val := by
  exact (DualTorusEmbedding.ofIso_sT F K (eτ) i).trans
    (congrArg (torusDualMap F K i.hom) (quadraticDualTorus_sT F E K h₂ τ q hq))

theorem quadraticMatchedTorus_killsCenter (y : a.lattice K) : (eT).KillsCenter y :=
  DualTorusEmbedding.ofIso_killsCenter F K (eτ) i y
    (quadraticDualTorus_killsCenter F E K h₂ τ q hq _)

theorem quadraticMatchedTorus_realizes (w : W) :
    (eT).Realizes w (torusAction F K a.torus (q w)⁻¹).toAddMonoidHom :=
  DualTorusEmbedding.ofIso_realizes F K (eτ) i (quadraticDualTorus_realizes F E K h₂ τ q hq w)

/-- The Galois-fixed restriction of the transported endoscopic element to `T_sc`. -/
def quadraticScRestriction : fixedDual (torusAction F K a.scTorus) :=
  (eT).fixedScRestriction F K a
    (fun y => quadraticMatchedTorus_killsCenter F E K h₂ τ q hq a i (a.corootMap K y))
    q.toMonoidHom hq (quadraticMatchedTorus_realizes F E K h₂ τ q hq a i)

local notation "κsc" => quadraticScRestriction F E K h₂ τ q hq a i

theorem quadraticScRestriction_val : (κsc).val = scRestriction F K a (eT).sT := rfl

theorem quadraticScRestriction_pullback :
    IsDualPullback F K (a.scToTorus ≫ i.hom) (κsc) (κ) := by
  intro x
  rw [quadraticScRestriction_val, quadraticMatchedTorus_sT]
  change torusDualMap F K a.scToTorus (torusDualMap F K i.hom (κ).val) (ofAdd x) = _
  rw [torusDualMap_comp, torusDualMap_apply]

theorem quadraticScRestriction_apply (x : a.scLattice K) :
    (κsc).val (ofAdd x) = (-1 : ℂˣ) ^ quadraticCoordinate F E K h₂ τ
      (x ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map (a.scToTorus ≫ i.hom)) := by
  rw [quadraticScRestriction_pullback F E K h₂ τ q hq a i x, quadraticKappa_apply]

section Pairing

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The local pairing on `T_sc` equals the norm-one pairing after pushforward. -/
theorem quadraticScRestriction_pairing (c : TorusH1 F K a.scTorus) (v : ℂˣ) :
    HasTorusValue F K a.scTorus (κsc) c v ↔
      HasTorusValue F K H (κ) (torusH1Map F K (a.scToTorus ≫ i.hom) c) v := by
  have hH : IsTorus (H).toGrp := WeilGm.normOne_isTorus_of_finite_separable F E
  have h := torusCupDescent F K a.scTorus H a.scPreimage_isTorus hH (a.scToTorus ≫ i.hom)
    (κsc) (κ) (quadraticScRestriction_pullback F E K h₂ τ q hq a i) c
  constructor
  · intro hv
    obtain ⟨w, hw, -⟩ := existsUnique_hasTorusValue F K H hH (κ)
      (torusH1Map F K (a.scToTorus ≫ i.hom) c)
    exact (h v w hv hw).symm ▸ hw
  · intro hv
    obtain ⟨w, hw, -⟩ := existsUnique_hasTorusValue F K a.scTorus a.scPreimage_isTorus (κsc) c
    exact (h w v hw hv) ▸ hw

/-- The norm-one pairing is unchanged on inverting its value. -/
theorem quadraticKappa_pairing_inv (c : TorusH1 F K H) (v : ℂˣ) :
    HasTorusValue F K H (κ) c v⁻¹ ↔ HasTorusValue F K H (κ) c v := by
  have hH : IsTorus (H).toGrp := WeilGm.normOne_isTorus_of_finite_separable F E
  have hk : (κ)⁻¹ = κ := by
    rcases quadraticKappa_cases F E K h₂ τ (κ)⁻¹ with h | h
    · exact False.elim (quadraticKappa_ne_one F E K h₂ τ (inv_eq_one.mp h))
    · exact h
  let := (H).comm
  obtain ⟨⟨-, -, -, d, hd, -⟩, -⟩ := torusDuality F K H hH
  rw [← hd, ← hd]
  have h : (d (component (torusAction F K H) (κ)) c)⁻¹ = d (component (torusAction F K H) (κ)) c := by
    rw [← MonoidHom.inv_apply, ← map_inv, ← map_inv, hk]
  exact ⟨fun hv => h.symm.trans (by rw [hv, inv_inv]), fun hv => h.symm.trans (by rw [hv])⟩

/-- For the transported point, the quasi-split factor `Δ_III₁` is the norm-one
pairing of the pushed-forward invariant. The inverse in the definition cancels. -/
theorem quadratic_isDeltaIIIOneValue_iff (γG : affinePoints G (CommAlgCat.of F F))
    (γT : affinePoints a.torus.toGrp (CommAlgCat.of F F)) (v : ℂˣ) :
    IsDeltaIIIOneValue F K a γG γT (eT).sT v ↔
      ∃ c : TorusH1 F K a.scTorus, IsInvariantClass F K a γG γT c ∧
        HasTorusValue F K H (κ) (torusH1Map F K (a.scToTorus ≫ i.hom) c) v := by
  rw [(eT).isDeltaIIIOneValue_iff F K a
    (fun y => quadraticMatchedTorus_killsCenter F E K h₂ τ q hq a i (a.corootMap K y))
    q.toMonoidHom hq (quadraticMatchedTorus_realizes F E K h₂ τ q hq a i)]
  exact exists_congr fun c => and_congr_right' ((quadraticScRestriction_pairing
    F E K h₂ τ q hq a i c v⁻¹).trans (quadraticKappa_pairing_inv F E K h₂ τ _ v))

end Pairing
end Langlands.Endoscopy.Data.SL2EllipticTorus
