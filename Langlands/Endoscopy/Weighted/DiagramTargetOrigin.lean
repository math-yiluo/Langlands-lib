import Langlands.Endoscopy.Weighted.DiagramWeylLangReduction
import Langlands.Endoscopy.Weighted.DiagramMatchingTransportReduction
import Langlands.Endoscopy.Weighted.DiagramUnramifiedToriProof
import Langlands.Endoscopy.Weighted.DiagramTorsionCoordinateProof
import Langlands.Endoscopy.Weighted.UnramifiedCentralTorsionProof

/-! # Integral origins on the endoscopic twisted space -/

noncomputable section
open AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois.Separable
open UnramifiedUnitLangProof DiagramTorsionCoordinate

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "Γ" => SeparableClosure F ≃ₐ[F] SeparableClosure F

namespace DiagramCentralCocycle

variable {Z : DiagramCentralCocycle D}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

private theorem periodic (σ : Γ) (x : D.H.affinePoints 𝔸) :
    PeriodicDefect σ ((σ • x)⁻¹ * x) := by
  have h := (diagram_smul_locallyConstant D.redH x).range_finite
  have hmem : ∀ n : ℕ, σ ^ n • x ∈ Set.range (fun τ : Γ => τ • x) :=
    fun n => ⟨σ ^ n, rfl⟩
  obtain ⟨i, j, hij, he⟩ := h.exists_lt_map_eq_of_forall_mem hmem
  change σ ^ i • x = σ ^ j • x at he
  have hx : σ ^ (j - i) • x = x := by
    apply MulAction.injective (σ ^ i)
    dsimp only
    rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hij.le, he]
  refine ⟨j - i, Nat.sub_pos_of_lt hij, ?_⟩
  change twistedProduct σ ((σ • x)⁻¹ * x) (j - i) = 1
  rw [twistedProduct_coboundary, hx, inv_mul_cancel]

private theorem unit_defect {ε : D.H.affinePoints 𝔸} (hε : Z.RationalH ε) (σ : Γ) :
    (σ • ε)⁻¹ * ε ∈ unramifiedUnit D.N := by
  obtain ⟨n, hn, hpn, hp⟩ := torsion_map (affinePointsTarget D.U.toGrp D.u 𝔸)
    (torsion_map (diagramExtensionPoints D.ξ) (Z.tame σ))
  rw [hε, ← Subgroup.mem_center_iff.mp (Z.centerH σ) ε, mul_inv_rev, mul_assoc,
    inv_mul_cancel, mul_one]
  exact inv_mem (unramifiedCentralTorsion F D.H D.redH D.N D.redN _
    (Z.centerH σ) n hn hpn hp)

/-- Every nonempty rational target torsor has an unramified integral point
in its reference coordinates. The starting point can have arbitrary level. -/
theorem exists_targetOrigin {ε : D.H.affinePoints 𝔸} (hε : Z.RationalH ε) :
    ∃ b ∈ unramifiedUnit D.N, Z.RationalH b := by
  let σ := diagramFrobenius F
  obtain ⟨b, hb, he⟩ := DiagramWeylLangReduction.exists_coboundary_of_periodicDefect
    D.redH D.N D.redN (unit_defect hε σ) (periodic σ ε)
  let S := MulAction.stabilizer Γ (b * ε⁻¹)
  have hI : separableInertia F ≤ S := by
    intro τ hτ
    have hbτ := DiagramUnramifiedToriProof.inertia_smul_eq_of_mem_unramifiedUnit
      D.N ⟨τ, hτ⟩ hb
    change τ • b = b at hbτ
    have hz : Z.z.val τ = 1 := Z.unramified ⟨τ, hτ⟩
    change τ • (b * ε⁻¹) = b * ε⁻¹
    rw [smul_mul', smul_inv', hbτ, hε, hz, map_one, map_one, one_mul]
  have hσ : σ ∈ S := by
    change σ • (b * ε⁻¹) = b * ε⁻¹
    rw [smul_mul', smul_inv']
    conv_rhs => rw [inv_mul_eq_iff_eq_mul.mp he, ← mul_assoc, mul_inv_cancel_right]
  have hS := diagram_closedSubgroup_eq_top S
    ((diagram_smul_locallyConstant D.redH (b * ε⁻¹)).isClosed_fiber _) hI hσ
  refine ⟨b, hb, fun τ => ?_⟩
  have hf : τ • (b * ε⁻¹) = b * ε⁻¹ :=
    show τ ∈ S by rw [hS]; exact Subgroup.mem_top _
  calc
    τ • b = τ • (b * ε⁻¹) * (τ • ε) := by rw [← smul_mul', inv_mul_cancel_right]
    _ = _ := by
      rw [hf, hε, ← mul_assoc, Subgroup.mem_center_iff.mp (Z.centerH τ) (b * ε⁻¹),
        mul_assoc, inv_mul_cancel_right]

/-- Choose an integral origin for the endoscopic twisted space. -/
def targetOrigin {ε : D.H.affinePoints 𝔸} (hε : Z.RationalH ε) :
    {b : D.H.affinePoints 𝔸 // b ∈ unramifiedUnit D.N ∧ Z.RationalH b} :=
  ⟨_, (exists_targetOrigin hε).choose_spec⟩

end DiagramCentralCocycle
end Langlands.Endoscopy.Weighted
