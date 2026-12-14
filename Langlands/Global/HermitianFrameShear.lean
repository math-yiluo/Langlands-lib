import Langlands.Global.FiniteAdeleShear
import Langlands.Global.HermitianUnitaryPivot

/-! # Moving a finite Hermitian frame into the middle-unit chart -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
open Langlands.Shimura Module

namespace Langlands.Global.WeilSiegel

section
variable {R D : Type} [CommRing R] [Algebra ℚ R] [Ring D] [Algebra R D]
    (σ : AlgebraInvolution R D) (a : D) (ha : σ a = a) (t : D) (ht : σ t = -t)
    (hc : Commute a t) (r s : R)

/-- Interchange the two hyperbolic coordinates. -/
def frameInterchange : frameUnitary σ a :=
  ⟨(LinearEquiv.refl R D).prodCongr (LinearEquiv.prodComm R D D), fun x y => by
    change σ x.1 * a * y.1 + (σ x.2.2 * y.2.1 + σ x.2.1 * y.2.2) = _
    rw [add_comm (σ x.2.2 * y.2.1)]
    rfl⟩

/-- A shear fixing the last coordinate. -/
def frameShear (ha : σ a = a) (t : D) (ht : σ t = -t) (hc : Commute a t) (r s : R) : frameUnitary σ a :=
  let c := -r ^ 2 * algebraMap ℚ R ((2 : ℚ)⁻¹)
  let q := c • a + s • (t * a)
  let w := frameInterchange σ a
  w * (⟨framePivot σ a (r • (1 : D)) 1 q,
    framePivot_pair σ a _ _ _ ha (by
      have he : c + c = -r ^ 2 := by
        unfold c
        rw [← mul_add,← map_add,show (2 : ℚ)⁻¹ + 2⁻¹ = 1 by norm_num,map_one,mul_one]
      have hq : q + σ q = (-r ^ 2) • a := by
        unfold q
        rw [σ.apply_add,σ.apply_smul,σ.apply_smul,σ.apply_mul,ht,ha,mul_neg,hc.eq,
          smul_neg,add_add_add_comm,add_neg_cancel,add_zero,← add_smul,he]
      rw [hq,σ.apply_smul,σ.apply_one,smul_mul_assoc,one_mul,mul_smul_comm,
        mul_one,smul_smul,← sq,neg_smul,add_neg_cancel])⟩ : frameUnitary σ a) * w

theorem frameShear_middle (x y z : D) :
    ((frameShear σ a ha t ht hc r s).val (x,y,z)).2.1 =
      linearShear (-a * x) y (a * z) t r (-r ^ 2 * algebraMap ℚ R ((2 : ℚ)⁻¹)) s := by
  let q := (-r ^ 2 * algebraMap ℚ R ((2 : ℚ)⁻¹)) • a + s • (t * a)
  change σ (1 : D) * (y + q * z - σ (r • (1 : D)) * a * x) = _
  simp only [q, linearShear, σ.apply_smul, σ.apply_one, one_mul, add_mul, smul_mul_assoc,
    mul_assoc,neg_mul,smul_neg]
  abel
end

local notation "Af" => FiniteAdeles ℚ

/-- Coprime determinants in the first two coordinates suffice for unitary
transport into the chart with invertible middle coordinate. -/
theorem exists_frameUnitary_middle {D : Type} [Ring D] [Algebra Af D]
    [Module.Free Af D] [Module.Finite Af D] (σ : AlgebraInvolution Af D) (a : D)
    (ha : σ a = a) (hu : IsUnit a) (t : Dˣ) (ht : σ t = -(t : D))
    (hc : ∀ z, Commute z (t : D)) (p : D × D × D)
    (h : IsCoprime (LinearMap.mul Af D p.1).det (LinearMap.mul Af D p.2.1).det) :
    ∃ g : frameUnitary σ a, IsUnit (g.val p).2.1 := by
  let L := Algebra.lmul Af D
  have hd : IsUnit (L (-a)).det := by
    rw [← LinearMap.isUnit_iff_isUnit_det]
    exact hu.neg.map L
  have he : IsCoprime (L (-a * p.1)).det (L p.2.1).det := by
    rw [map_mul, map_mul, isCoprime_mul_unit_left_left hd]
    exact h
  have hc' (x : D) := (hc x).symm.map L
  obtain ⟨r,s,hs⟩ := exists_unit_finiteShear (L (-a * p.1)) (L p.2.1) (L (a * p.2.2))
    (L t) (t.isUnit.map L) (hc' _) (hc' _) (hc' _) he
  refine ⟨frameShear σ a ha t ht (hc a) r s, ?_⟩
  rw [frameShear_middle σ a ha t ht (hc a) r s p.1 p.2.1 p.2.2, ← Algebra.lmul_isUnit_iff (R := Af)]
  unfold L at hs
  simp only [linearShear, map_add, map_smul, map_mul] at hs ⊢
  exact hs

end Langlands.Global.WeilSiegel
