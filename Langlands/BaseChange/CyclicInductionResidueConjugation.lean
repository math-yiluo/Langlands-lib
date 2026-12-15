import Langlands.BaseChange.AuxiliaryLocalRigidity
import Langlands.BaseChange.EllipticConjugationCompactness
import Langlands.Group.GL.IntegralSubgroup

/-! # Integral conjugation for elements with irreducible reduction -/

noncomputable section
namespace Langlands.BaseChange
open Matrix ValuativeRel ResidueRigidity
open Langlands.GeneralLinearGroup (integralSubgroup)

private theorem isUnit_of_intertwine_irreducible {k : Type*} [Field k] {n : ℕ}
    {A B X : Matrix (Fin n) (Fin n) k} (hA : Irreducible A.charpoly)
    (hX : X ≠ 0) (he : A * X = X * B) : IsUnit X := by
  obtain ⟨v, hv⟩ : ∃ v, X *ᵥ v ≠ 0 := by
    by_contra! h
    apply hX
    ext i j
    simpa using congrFun (h (Pi.single j 1)) i
  have hu := isUnit_cyclicBasisMatrix_of_irreducible hA hv
  have h : cyclicBasisMatrix A (X *ᵥ v) = X * cyclicBasisMatrix B v := by
    ext i j
    have hp : A ^ (j : ℕ) * X = X * B ^ (j : ℕ) :=
      (show SemiconjBy X B A from he.symm).pow_right j |>.symm
    change (A ^ (j : ℕ) *ᵥ (X *ᵥ v)) i = _
    rw [mulVec_mulVec, hp, ← mulVec_mulVec, Matrix.mul_apply]
    simp only [mulVec, dotProduct, cyclicBasisMatrix, Matrix.of_apply]
  rw [h, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hu
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_of_mul_isUnit_left hu

/-- An integral conjugate of an element with irreducible reduction belongs to its
    integral-subgroup orbit. -/
def CyclicInductionResidueConjugation : Prop :=
  ∀ {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {n : ℕ} [NeZero n] (w : Matrix.GeneralLinearGroup (Fin n) 𝒪[K]),
    Irreducible (w.val.map (IsLocalRing.residue 𝒪[K])).charpoly →
    ∀ g : GeneralLinear n K, g⁻¹ * integralMap w * g ∈ integralSubgroup (Fin n) 𝒪[K] →
    ∃ k ∈ integralSubgroup (Fin n) 𝒪[K], k⁻¹ * integralMap w * k = g⁻¹ * integralMap w * g


theorem cyclicInductionResidueConjugation : CyclicInductionResidueConjugation := by
  intro K _ _ _ _ n _ w hw g hg
  obtain ⟨b, hb⟩ := (mem_range_integralMap_iff (g⁻¹ * integralMap w * g)).mpr hg
  obtain ⟨c, G, hc, he, hG⟩ := exists_integral_scaling g.val g.ne_zero
  have h : w.val * G = G * b.val := by
    have h' : integralMap w * g = g * integralMap b := by
      rw [hb, ← mul_assoc, mul_inv_cancel_left]
    have h'' := congrArg Units.val h'
    change w.val.map 𝒪[K].subtype * g.val = g.val * b.val.map 𝒪[K].subtype at h''
    rw [he, Matrix.mul_smul, Matrix.smul_mul] at h''
    apply map_subtype_injective
    simp only [Matrix.map_mul]
    exact smul_right_injective _ hc h''
  have hu : IsUnit G := by
    have hr := congrArg (fun M : Matrix (Fin n) (Fin n) 𝒪[K] => M.map (IsLocalRing.residue 𝒪[K])) h
    simp only [Matrix.map_mul] at hr
    have hx := isUnit_of_intertwine_irreducible hw hG hr
    rw [Matrix.isUnit_iff_isUnit_det] at hx ⊢
    by_contra hn
    apply hx.ne_zero
    change ((IsLocalRing.residue 𝒪[K]).mapMatrix G).det = 0
    rw [← RingHom.map_det]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr hn
  refine ⟨integralMap hu.unit, (mem_range_integralMap_iff (integralMap hu.unit)).mp ⟨hu.unit, rfl⟩, ?_⟩
  rw [← hb, ← map_inv, ← map_mul, ← map_mul]
  apply congrArg integralMap
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  exact Units.ext h

end Langlands.BaseChange
