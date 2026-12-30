import Langlands.Stabilization.Geometric.Descent.ParameterLocal
import Langlands.Stabilization.Elliptic.PairExtensionProof

/-! # Realization of a given torus parameter in the Galois L-group -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Galois Langlands.ProfiniteCohomology
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular Elliptic
open Elliptic.KerOneFiniteLevel Elliptic.KottwitzBoundaryProof

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
  (hG : IsConnectedReductive G) (a : Choice F G) (M : DualModel F G L)
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "K" => AlgebraicClosure F
local notation "A" => dualCentreRep hG

/-- Averaging in the cocharacter lattice passes from ellipticity on
 cocharacters to ellipticity on the integral dual. -/
theorem ellipticTorus_of_choice (ha : Langlands.Endoscopy.LocalDuality.IsEllipticChoice F K a) :
    IsEllipticTorus a := by
  have hker : (Elliptic.torusAction a).ker ≤ (scAction a).ker := by
    intro g hg
    have hg' : Elliptic.torusAction a g = 1 := hg
    rw [MonoidHom.mem_ker]
    apply LinearMap.ext
    intro x
    apply a.corootMap_injective K
    exact (a.corootMap_galois K g x).symm.trans (LinearMap.congr_fun hg' _)
  have : Finite (Γ ⧸ (scAction a).ker) :=
    Subgroup.quotient_finite_of_isOpen _ (Subgroup.isOpen_mono hker (torusAction_open a))
  let := Fintype.ofFinite (Γ ⧸ (scAction a).ker)
  let τ := QuotientGroup.lift (scAction a).ker (scAction a) (le_refl _)
  intro f hf
  apply LinearMap.ext
  intro x
  let y := ∑ q, τ q x
  have hy : y = 0 := by
    apply ha
    intro g
    unfold y
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (QuotientGroup.mk g)) _ _ fun q => ?_
    change τ (QuotientGroup.mk g) (τ q x) = τ (QuotientGroup.mk g * q) x
    rw [map_mul]
    rfl
  have hv (q : Γ ⧸ (scAction a).ker) : f (τ q x) = f x := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact hf g x
  have hs : f y = (Fintype.card (Γ ⧸ (scAction a).ker) : ℤ) * f x := by
    simp only [y, map_sum, hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hy, map_zero] at hs
  exact (mul_eq_zero.mp hs.symm).resolve_left (by positivity)

/-- A realization retains the common torus and the Galois lifts acting on it.
The lift over each Galois element need not be part of a splitting. -/
def Realizes (t : TorusPoints a) (D : GaloisEllipticDatum F L) : Prop :=
  D.D.s = M.embed a (mulPoint a t) ∧ (M.embed a).range ≤ D.D.dual ∧
    ∀ σ : Γ, ∃ g : ComplexGL L.n, (g, σ) ∈ D.D.group ∧
      ∀ z, g * M.embed a z * g⁻¹ = M.embed a (PairLift.act a σ z)

theorem realizes_cocycle {t : TorusPoints a} {D : GaloisEllipticDatum F L}
    (h : Realizes a M t D) : D.D.cocycle = PairLift.cocycle M a (mulPoint a t) := by
  funext σ
  obtain ⟨g, hg, he⟩ := h.2.2 σ
  have hc : D.D.s * g * D.D.s⁻¹ = D.D.cocycle σ * g :=
    congrArg Prod.fst (D.D.conj (g, σ) hg)
  rw [h.1] at hc
  unfold PairLift.cocycle
  rw [map_mul, show M.embed a (PairLift.act a σ (mulPoint a t))⁻¹ =
    (M.embed a (PairLift.act a σ (mulPoint a t)))⁻¹ from
      map_inv (M.embed a) (PairLift.act a σ (mulPoint a t)), ← he]
  apply mul_right_cancel (b := g)
  rw [← hc]
  group

/-- Translation of the Galois equation into the sign convention of `ad s`. -/
theorem asMatrix_eq_iff (z : cocycles A 1) (t : TorusPoints a) :
    asMatrix hG a M z = PairLift.cocycle M a (mulPoint a t) ↔
      ∀ σ : Γ, t - torusAct a σ t = (centreInTorus hG a).hom (val A z σ) := by
  rw [funext_iff]
  apply forall_congr'
  intro σ
  unfold asMatrix centreMatrix PairLift.cocycle
  rw [(M.isDual a).1.eq_iff]
  constructor
  · intro h
    exact congrArg (addPoint a) h.symm
  · intro h
    exact congrArg (mulPoint a) h.symm

/-- The image criterion with the Galois endoscopic datum as witness. -/
theorem realizes_iff (ha : Langlands.Endoscopy.LocalDuality.IsEllipticChoice F K a)
    (t : TorusPoints a) :
    (∃ D : GaloisEllipticDatum F L, Realizes a M t D) ↔
      ∃ z ∈ localKernel A, ∀ σ : Γ, t - torusAct a σ t =
        (centreInTorus hG a).hom (val A z σ) := by
  constructor
  · rintro ⟨D, hD⟩
    have hc := realizes_cocycle a M hD
    have hl : IsLocallyConstant D.D.cocycle := by
      rw [hc]
      exact (torusAct_locallyConstant a t).comp
        (fun u => M.embed a (mulPoint a t * (mulPoint a u)⁻¹))
    obtain ⟨z, hz⟩ := exists_asMatrix hG a M _ hl D.D.isCocycle
    refine ⟨z, (asMatrix_local hG a M z).mpr ?_, (asMatrix_eq_iff hG a M z t).mp (hz.trans hc)⟩
    rw [hz]
    exact ⟨D.finite_lift, D.real_lift⟩
  · rintro ⟨z, hz, he⟩
    have he' := (asMatrix_eq_iff hG a M z t).mpr he
    have hc := asMatrix_isCocycle hG a M z
    have hl := (asMatrix_local hG a M z).mp hz
    rw [he'] at hc hl
    obtain ⟨E, hle, hclosed, hsemi, hker, ht, hal, ⟨U, hop, htr⟩, hconj, hell⟩ :=
      pairExtension M a (ellipticTorus_of_choice a ha)
        (fun v => (dualModelCentre M hG a v).mpr) (mulPoint a t) hc
    let D : ExtensionDatum L := {
      group := E
      le := hle
      isClosed := hclosed.preimage continuous_subtype_val
      onto := fun σ => (hal σ).imp fun _ h => h.1
      s := M.embed a (mulPoint a t)
      s_mem := (M.isDual a).2.1 ⟨_, rfl⟩
      semisimple := hsemi
      dual_eq := hker
      outer_open := by
        refine ⟨U, hop, fun x hx hσ => ⟨x.1, ?_, fun _ _ => rfl⟩⟩
        rcases x with ⟨g, σ⟩
        simpa [Prod.mk_mul_mk] using E.mul_mem hx (E.inv_mem (htr σ hσ))
      cocycle := PairLift.cocycle M a (mulPoint a t)
      isCocycle := hc
      conj := hconj }
    exact ⟨⟨D, hell, hl.1, hl.2⟩, rfl, ht, hal⟩

end Langlands.Stabilization.Geometric.Descent.Parameter
