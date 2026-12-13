import Langlands.Representation.RealReductive.ComplexHermitianTwistedBumpStatement
import Langlands.Representation.RealReductive.ComplexTwistedInvariantBumpProof
import Langlands.Representation.RealReductive.ComplexTwistedWeylDomainProof

/-! # Right translation of localized tests -/

namespace Langlands.RealReductive

open Filter Set Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula
open TwistedWeyl
open scoped ContDiff Matrix.Norms.L2Operator _root_.Topology

set_option autoImplicit false

variable {n : ℕ}

local notation "A" => MatrixAlgebra n
local notation "G" => ComplexGroup n
local notation "κ" => compactInvolution n
local notation "K" => AlgebraInvolution.unitary (compactInvolution n)

set_option maxHeartbeats 1300000 in
variable (n) in
theorem complexHermitianTwistedBump : ComplexHermitianTwistedBumpStatement n := by
  intro σ J hJ hσ U hU hReg hConj a ha
  obtain ⟨j, hj, hjs, hjj⟩ := exists_hermitian_twist_unit σ J hJ hσ
  have hjK : j ∈ K :=
    (mem_compactUnitary_iff_star j).mpr (hjs.trans (eq_inv_of_mul_eq_one_left hjj))
  let e : G ≃ₜ G := Homeomorph.mulRight j
  let eK : K ≃ₜ K := Homeomorph.mulRight (⟨j, hjK⟩ : K)
  have he (g : G) : e (e g) = g := by
    change (g * j) * j = g
    rw [mul_assoc, hjj, mul_one]
  have heK (k : K) : eK (eK k) = k := Subtype.ext (he k.val)
  let V := eK ⁻¹' U
  have hV : IsOpen V := hU.preimage eK.continuous
  have hVReg (k : K) (hk : k ∈ V) : ClozelRealPlace.IsRegular (k.val * k.val) := by
    have hr := hReg (eK k) hk
    rw [twistedNorm_eq_compact σ hσ hj hjs hjj] at hr
    change ClozelRealPlace.IsRegular ((κ).twistedNorm (e (e k.val))) at hr
    rwa [he, compactTwistedNorm_eq_sq k.2] at hr
  have hVConj (x k : K) (hk : k ∈ V) : x⁻¹ * k * x ∈ V := by
    let l := x⁻¹ * k * x
    refine hConj (eK k) (eK l) ?_ hk
    apply (hermitianTwistedConjugacy_mul_right_iff K σ hσ hj hjj (eK k).val (eK l).val).mpr
    change IsTwistedConjugate K (κ).inverseUnits (e (e k.val)) (e (e l.val))
    rw [he, he]
    exact ⟨x.val, x.2, by rw [compactInverseUnits_eq_self_of_mem_compact x.2]; rfl⟩
  have haV : eK a ∈ V := by
    change eK (eK a) ∈ U
    rwa [heK]
  obtain ⟨C, hC, hCU, b, hbConj, hbSupport, hbSmooth, hbNonneg, hbPos⟩ :=
    complexTwistedInvariantBump n V hV hVReg hVConj (eK a) haV
  refine ⟨e '' C, hC.image e.continuous, ?_, b ∘ e, ?_, ?_, ?_, ?_, hbPos⟩
  · rintro _ ⟨k, hk, rfl⟩
    obtain ⟨l, hl, rfl⟩ := hCU hk
    exact ⟨eK l, hl, rfl⟩
  · intro g g' h
    exact hbConj _ _ ((hermitianTwistedConjugacy_mul_right_iff ⊤ σ hσ hj hjj g g').mp h)
  · intro g hg
    have heg : e g ∈ tsupport b := tsupport_comp_subset_preimage b e.continuous hg
    obtain ⟨k, hkC, hk⟩ := mem_iUnion₂.mp (hbSupport heg)
    refine mem_iUnion₂.mpr ⟨e k, mem_image_of_mem e hkC, ?_⟩
    apply (hermitianTwistedConjugacy_mul_right_iff ⊤ σ hσ hj hjj (e k) g).mpr
    change IsTwistedConjugate ⊤ (κ).inverseUnits (e (e k)) (e g)
    rwa [he]
  · intro g
    obtain ⟨F, hF, hEq⟩ := hbSmooth (e g)
    have hmul : ContDiffAt ℝ ∞ (fun X : A => X * j.val) g.val :=
      contDiffAt_id.mul contDiffAt_const
    exact ⟨fun X => F (X * j.val), hF.comp g.val hmul,
      (e.continuous.continuousAt (x := g)).eventually hEq⟩
  · intro k
    exact hbNonneg (eK k)

end Langlands.RealReductive
