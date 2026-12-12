import Langlands.Representation.RealReductive.ComplexTwistedWeylDomainStatement
import Langlands.Representation.RealReductive.ComplexTwistedWeylLocalSectionProof

/-! # Translation from the square torus -/

namespace Langlands.RealReductive

open Filter Set Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula
open TwistedWeyl
open scoped Matrix.Norms.L2Operator _root_.Topology

set_option autoImplicit false

variable {n : ℕ}

local notation "A" => MatrixAlgebra n
local notation "G" => ComplexGroup n
local notation "κ" => compactInvolution n
local notation "K" => AlgebraInvolution.unitary (compactInvolution n)
local notation "Reg" => ClozelRealPlace.IsRegular

/-- Right translation by the Hermitian twist unit identifies the two twisted actions,
on every subgroup of the conjugating group. -/
theorem hermitianTwistedConjugacy_mul_right_iff (P : Subgroup G)
    (σ : AlgebraInvolution ℝ A)
    {J : Matrix (Fin n) (Fin n) ℂ} (hσ : ∀ X : A, σ X () = J * star (X ()) * J)
    {j : G} (hj : matrixOf j = J) (hjj : j * j = 1) (u v : G) :
    IsTwistedConjugate P σ.inverseUnits u v ↔
      IsTwistedConjugate P (κ).inverseUnits (u * j) (v * j) := by
  have h (x : G) : twistedConj (κ).inverseUnits x (u * j) =
      twistedConj σ.inverseUnits x u * j := by
    rw [twistedConj_apply, compactInverseUnits_apply,
      ← twistedConj_mul_hermitian_twist_unit σ hσ hj hjj]
    rfl
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, h x⟩
  · rintro ⟨x, hx, he⟩
    exact ⟨x, hx, mul_right_cancel ((h x).symm.trans he)⟩

set_option maxHeartbeats 1600000 in
variable (n) in
theorem complexTwistedWeylDomain : ComplexTwistedWeylDomainStatement n := by
  intro σ J hJ hσ a haReg
  obtain ⟨j, hj, hjs, hjj⟩ := exists_hermitian_twist_unit σ J hJ hσ
  have hjK : j ∈ K :=
    (mem_compactUnitary_iff_star j).mpr (hjs.trans (eq_inv_of_mul_eq_one_left hjj))
  let a' : G := a.val * j
  have ha' : a' ∈ K := (K).mul_mem a.2 hjK
  have hr : Reg (a' * a') := by
    rwa [twistedNorm_eq_compact σ hσ hj hjs hjj, compactTwistedNorm_eq_sq ha'] at haReg
  let T := twistedCentralizer σ.inverseUnits a.val
  have hT : T = squareTorus a' :=
    (twistedCentralizer_eq_compact σ hσ hj hjj _).trans (compactTwistedCentralizer_eq ha' hr)
  have hTK : T ≤ K := by
    rw [hT]
    exact inf_le_left
  have hTC : IsCompact (T : Set G) := by
    rw [hT]
    exact squareTorus_isCompact ha' hr
  refine ⟨hTK, hTC, ?_, ?_⟩
  · intro t hreg
    have ht' : t.val ∈ squareTorus a' := hT ▸ t.2
    have htK : t.val * a' ∈ K := (K).mul_mem (hTK t.2) ha'
    have hreg' : Reg ((t.val * a') * (t.val * a')) := by
      rwa [twistedNorm_eq_compact σ hσ hj hjs hjj, mul_assoc,
        compactTwistedNorm_eq_sq htK] at hreg
    have hc := squareTorus_commute hr ht' (self_mem_squareTorus ha')
    have he := compactTwistedCentralizerLie_eq_of_regular_commute htK ha'
      hreg' hr (hc.mul_left (Commute.refl a'))
    unfold twistedCentralizerLie at he ⊢
    rw [twistLinear_eq_compact σ hσ hj hjj, mul_assoc, twistLinear_eq_compact σ hσ hj hjj]
    exact he
  · let S : Set K := {k | ∃ t : T, Reg (σ.twistedNorm (t.val * a.val)) ∧
        IsTwistedConjugate K σ.inverseUnits (t.val * a.val) k.val}
    refine ⟨interior S, isOpen_interior, ?_, interior_subset, ?_⟩
    · rw [mem_interior_iff_mem_nhds]
      let V : Set (squareTorus a') := {t | Reg ((t.val * a') * (t.val * a'))}
      have hV : V ∈ 𝓝 (1 : squareTorus a') := by
        refine ((isOpen_regular n).preimage ?_).mem_nhds ?_
        · exact (continuous_subtype_val.mul continuous_const).mul
            (continuous_subtype_val.mul continuous_const)
        · change Reg (((1 : G) * a') * (1 * a'))
          rwa [one_mul]
      obtain ⟨_, _, _, hsec⟩ := complexTwistedWeylLocalSection n a' ha' hr V hV
      have hc : Continuous (fun k : K => k.val * j) := continuous_subtype_val.mul continuous_const
      filter_upwards [(hc.continuousAt (x := a)).eventually hsec] with k hk
      obtain ⟨t, ht, _, hconj⟩ := hk
      have htT : t.val ∈ T := hT.symm ▸ t.2
      have htK : t.val * a' ∈ K := (K).mul_mem (hTK htT) ha'
      have hparam : (t.val * a.val) * j = t.val * a' := mul_assoc _ _ _
      refine ⟨⟨t.val, htT⟩, ?_, ?_⟩
      · rwa [twistedNorm_eq_compact σ hσ hj hjs hjj, hparam, compactTwistedNorm_eq_sq htK]
      · apply twistedConjugacyInK n σ J hJ hσ _ _ ((K).mul_mem (hTK htT) a.2) k.2
        exact (hermitianTwistedConjugacy_mul_right_iff ⊤ σ hσ hj hjj _ _).mpr
          (hparam.symm ▸ hconj)
    · rintro k l ⟨x, hx, he⟩ hk
      let xK : K := ⟨x, hx⟩
      have hθK : σ.inverseUnits x ∈ K := by
        rw [inverseUnits_eq_twist_star σ hσ hj, ← compactInverseUnits_apply,
          compactInverseUnits_eq_self_of_mem_compact hx]
        exact (K).mul_mem ((K).mul_mem hjK hx) hjK
      let e : K ≃ₜ K := (Homeomorph.mulLeft xK⁻¹).trans
        (Homeomorph.mulRight (⟨σ.inverseUnits x, hθK⟩ : K))
      have hm : MapsTo e S S := by
        rintro k' ⟨t, hreg, y, hy, hy'⟩
        refine ⟨t, hreg, y * x, (K).mul_mem hy hx, ?_⟩
        change twistedConj σ.inverseUnits (y * x) (t.val * a.val) =
          twistedConj σ.inverseUnits x k'.val
        rw [← twistedConj_mul, twistedConj_apply σ.inverseUnits y, hy']
      have hel : e k = l := Subtype.ext he
      exact hel ▸ e.isOpenMap.mapsTo_interior hm hk

end Langlands.RealReductive
