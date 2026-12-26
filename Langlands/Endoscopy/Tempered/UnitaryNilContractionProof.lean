import Langlands.Endoscopy.Tempered.UnitaryNilContractionStatement
import Langlands.Endoscopy.Tempered.GradedContractionProof
import Langlands.Endoscopy.Tempered.UnitaryNilConvergenceProof

/-! # Contracting a unitary nilpotent element by the split torus -/

noncomputable section
namespace Langlands.Endoscopy.UnitaryRegular
open _root_.Matrix QuasiSplitUnitary Tempered Tempered.TraceCartan Generic
  Generic.UnitaryLowerRank UnitaryFlag NilConvergence
open scoped _root_.Matrix

namespace NilContraction

variable {F : Type} [Field F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] {n : ℕ}

private theorem torus (p : Fˣ) (d : Fin n → ℤ) (hd : ∀ i, d i.rev = -d i) :
    ∃ u : groupOf (conjugation a) n, u.val.val = weightDiagonal (Extension a) p d := by
  let b := fun i => algebraMap F (Extension a) ((p : F) ^ d i)
  have hb (i : Fin n) : b i ≠ 0 :=
    (map_ne_zero (algebraMap F (Extension a))).mpr (zpow_ne_zero _ (Units.ne_zero _))
  let u : (Mat a n)ˣ := {
    val := diagonal b
    inv := diagonal fun i => (b i)⁻¹
    val_inv := by rw [diagonal_mul_diagonal]; simp only [mul_inv_cancel₀ (hb _), diagonal_one]
    inv_val := by rw [diagonal_mul_diagonal]; simp only [inv_mul_cancel₀ (hb _), diagonal_one] }
  refine ⟨⟨u, ?_⟩, rfl⟩
  rw [mem_groupOf_iff_signedForm _ (invol a)]
  intro x y
  rw [signedForm_apply, signedForm_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrev : conjugation a (b i.rev) = (b i)⁻¹ := by
    unfold b
    rw [AlgEquiv.commutes, hd, _root_.zpow_neg, map_inv₀]
  change (diagonal b *ᵥ x) i * (_ * conjugation a ((diagonal b *ᵥ y) i.rev)) = _
  rw [mulVec_diagonal, mulVec_diagonal, map_mul, hrev]
  calc
    _ = (b i * (b i)⁻¹) * (x i * ((-1) ^ i.val * conjugation a (y i.rev))) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (hb i), one_mul]

private theorem reduces (w : Valuation (Extension a) NNReal)
    (hσ : ∀ z, w z ≤ 1 → w (conjugation a z) ≤ 1) :
    (coords a n).ReducesLines
      ((GeneralLinearGroup.integralSubgroup (Fin n) w.integer).comap
        (groupOf (conjugation a) n).subtype) := by
  intro i hi z hz hzz hzo
  have hrev : i.val < i.rev.val := by rw [Fin.val_rev]; omega
  obtain ⟨g,hg,hk,hf,hz'⟩ := exists_integral_reduction (conjugation a) (invol a) w hσ
    (i := i) (fun h => by rw [h] at hrev; exact lt_irrefl _ hrev) hrev.le hz hzz hzo
  exact ⟨⟨⟨g,hg⟩,hk⟩,hf,hz'⟩

end NilContraction

open NilContraction in
set_option maxHeartbeats 1600000 in
theorem unitaryNilContraction : UnitaryNilContractionStatement := by
  intro F _ _ _ _ _ a _ n M G Y p hp x hx hn
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  let := LocalField.FiniteExtension.normedField F (Extension a)
  let := LocalField.FiniteExtension.normedAlgebra F (Extension a)
  let := LocalField.FiniteExtension.ultrametric F (Extension a)
  let := unitaryAdjoint a n
  let w := LocalGalois.spectralValuation F (Extension a)
  let K := (GeneralLinearGroup.integralSubgroup (Fin n) w.integer).comap G.subtype
  have hσ (z : Extension a) (hz : w z ≤ 1) : w (conjugation a z) ≤ 1 := by
    change spectralNorm F (Extension a) (conjugation a z) ≤ 1
    rw [← spectralNorm_eq_of_equiv]
    exact hz
  have hp' := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hp
  have hinj : Function.Injective fun j : ℤ => (p : F) ^ j := by
    intro i j hij
    apply (zpow_right_strictAnti₀ (norm_pos_iff.mpr (Units.ne_zero p)) hp').injective
    simpa only [norm_zpow] using congrArg norm hij
  have hM (z : Mat a n) (hz : z ∈ M) : (p : F) • z ∈ M := by
    have hpm : algebraMap F (Extension a) (p : F) ∈ w.integer := by
      change spectralNorm F (Extension a) (algebraMap F (Extension a) (p : F)) ≤ 1
      rw [spectralNorm_extends]
      exact hp'.le
    intro i j
    rw [Matrix.smul_apply, Algebra.smul_def]
    exact w.integer.mul_mem hpm (hz i j)
  obtain ⟨h,f,hh,hf,-,hxf,hhx,hhf⟩ := triple a n x hn
  let W := fun j : ℤ => Module.End.eigenspace h.mulVecLin (j : Extension a)
  obtain ⟨ht,hi,hz,-,hy⟩ := relativeWeights Y (halfTrace a) comm nondegenerate x
    ⟨h,hh⟩ ⟨f,hf⟩ hn hxf hhx hhf
  refine gradedContraction G Y (coords a n) K (LinearEquiv.refl (Extension a) _)
    (AlgEquiv.refl (R := F) (A₁ := Mat a n)) M p (fun _ _ => rfl) (fun _ _ => rfl)
    (reduces a w hσ) (nd a n) (center a n) hinj hM (fun k => k.property.1)
    ?_ W ht hi ?_ x hx hz ?_
  · intro d hd _
    constructor
    · intro t i j
      by_cases hij : i = j
      · subst j
        rw [degreeProjector, diagonal_apply_eq]
        split
        · exact w.integer.one_mem
        · exact w.integer.zero_mem
      · rw [degreeProjector, diagonal_apply_ne _ hij]
        exact w.integer.zero_mem
    · intro k
      obtain ⟨u, hu⟩ := torus a p d hd
      refine ⟨k.val⁻¹ * u * k.val, ?_⟩
      change k.val.val.val * ((k.val.val⁻¹).val * u.val.val * k.val.val.val) =
        weightDiagonal (Extension a) p d * k.val.val.val
      rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, hu]
  · intro i j hij u hu v hv
    exact orthogonal a n ⟨h,hh⟩ i j hij u v (Module.End.mem_eigenspace_iff.mp hu)
      (Module.End.mem_eigenspace_iff.mp hv)
  · intro z hpos
    obtain ⟨y,hy',-,heq⟩ := hy 1 (by decide) z.val z.property hpos
    exact ⟨⟨y,hy'⟩,heq⟩

end Langlands.Endoscopy.UnitaryRegular
