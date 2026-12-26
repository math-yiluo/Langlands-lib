import Langlands.Endoscopy.Tempered.UnitaryGradedCompactStatement
import Langlands.Endoscopy.Tempered.GradedCompactProof
import Langlands.Endoscopy.Classical.UnitaryIwasawaProof
import Langlands.Endoscopy.Generic.UnitaryLowerRankProof
import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient

/-! # Reduction of graded unitary flags over the spectral extension -/

noncomputable section
namespace Langlands.Endoscopy.UnitaryRegular
open _root_.Matrix HarmonicAnalysis QuasiSplitUnitary Tempered Tempered.TraceCartan Generic Generic.UnitaryLowerRank
open scoped _root_.Matrix
namespace UnitaryFlag

variable {F : Type} [Field F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ)

omit [Fact (¬ IsSquare (a : F))] in
theorem invol : conjugation a * conjugation a = 1 := by
  ext x : 1
  exact star_star x

def coords : IsotropicFlagCoordinates (groupOf (conjugation a) n) (Extension a) n (n/2)
    (UnitaryGroup.ringInvo (conjugation a).toAlgHom
      (involutive_of_mul_self _ (invol a))) (formSign n) where
  ρ := (groupOf (conjugation a) n).subtype
  B := signedForm (conjugation a) (invol a)
  size := by omega
  axis i _ x := by rw [signedForm_single_left]; simp
  invariant g x y := (mem_groupOf_iff_signedForm _ (invol a) g.val).mp g.property x y

theorem nd : (coords a n).B.Nondegenerate := by
  intro x hx
  funext i
  have he := hx (Pi.single i.rev 1)
  change signedForm (conjugation a) (invol a) x _ = 0 at he
  simpa [signedForm_single_right] using he

theorem center (z : Fin n → Extension a) (hz : (coords a n).B z z = 0)
    (h : ∀ j : Fin n, j.val < n/2 → z j = 0 ∧ z j.rev = 0) : z = 0 := by
  have aux (i : Fin n) (hi : i ≠ i.rev) : z i = 0 := by
    by_cases hk : i.val < n/2
    · exact (h i hk).1
    have he : i.val ≠ i.rev.val := fun h => hi (Fin.ext h)
    rw [Fin.val_rev] at he
    simpa only [Fin.rev_rev] using (h i.rev (by rw [Fin.val_rev]; omega)).2
  funext i
  by_cases hi : i = i.rev
  · change signedForm (conjugation a) (invol a) z z = 0 at hz
    rw [signedForm_apply, Finset.sum_eq_single i] at hz
    · rw [← hi] at hz
      simpa using hz
    · intro j _ hj
      have hne : j ≠ j.rev := by
        intro he
        apply hj
        have h₁ := congrArg Fin.val he
        have h₂ := congrArg Fin.val hi
        rw [Fin.val_rev] at h₁ h₂
        exact Fin.ext (by omega)
      rw [aux j hne, zero_mul]
    · simp
  exact aux _ hi

private theorem form (u v : Fin n → Extension a) :
    (coords a n).B u v = star (star u ⬝ᵥ (J a n *ᵥ v)) := by
  change u ⬝ᵥ (J a n *ᵥ star v) = _
  simp [dotProduct, mulVec, UnitaryLowerRank.J, Shimura.KottwitzDual.signedAntidiagonal, mul_comm]

theorem orthogonal [CharZero F] (h : lieSpace a n)
    (i j : ℤ) (hij : i+j ≠ 0) (u v : Fin n → Extension a)
    (hu : h.val *ᵥ u = (i : Extension a) • u) (hv : h.val *ᵥ v = (j : Extension a) • v) :
    (coords a n).B u v = 0 := by
  have hh : h.valᴴ * J a n + J a n * h.val = 0 := h.property
  have hs := congrArg (fun M : Mat a n => star u ⬝ᵥ (M *ᵥ v)) hh
  simp only [add_mulVec, dotProduct_add, zero_mulVec, dotProduct_zero, ← mulVec_mulVec] at hs
  rw [dotProduct_mulVec, ← star_mulVec, hu, hv, star_smul, star_intCast, mulVec_smul,
    smul_dotProduct, dotProduct_smul, ← add_smul, ← Int.cast_add, smul_eq_mul] at hs
  rw [form, (mul_eq_zero.mp hs).resolve_left (Int.cast_ne_zero.mpr hij), star_zero]

end UnitaryFlag
open UnitaryFlag

set_option maxHeartbeats 1300000 in
/-- Use the integral isometries of the spectral lattice to straighten lines. -/
theorem unitaryGradedCompact : UnitaryGradedCompactStatement := by
  intro F _ _ _ _ _ a _ n G h W ht hi
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  let := LocalField.FiniteExtension.normedField F (Extension a)
  let := LocalField.FiniteExtension.normedAlgebra F (Extension a)
  let : ProperSpace (Extension a) := FiniteDimensional.proper F (Extension a)
  let w := LocalGalois.spectralValuation F (Extension a)
  let K := (GeneralLinearGroup.integralSubgroup (Fin n) w.integer).comap G.subtype
  have hO : IsCompact (w.integer : Set (Extension a)) := by
    convert isCompact_closedBall (0 : Extension a) 1 using 1
    ext z
    rw [Metric.mem_closedBall, dist_zero_right]
    rfl
  have hs : IsClosed (G : Set (Mat a n)ˣ) := by
    let : IsModuleTopology F (Extension a) := isModuleTopologyOfFiniteDimensional
    let : IsModuleTopology F (Mat a n) := isModuleTopology_matrix F _ _
    have hc : Continuous fun g : (Mat a n)ˣ => sigma a n g.val * J a n * g.val :=
      (((continuous_of_linearMap' (sigma a n)).comp Units.continuous_val).mul
        continuous_const).mul Units.continuous_val
    convert isClosed_eq hc (continuous_const (y := J a n)) using 1
    exact Set.ext (fun g => unitary_mem a n g)
  have hK : IsCompact (K : Set G) := hs.isClosedEmbedding_subtypeVal.isCompact_preimage
    (GeneralLinearGroup.isCompact_integralSubgroup (Fin n) _ hO)
  refine gradedCompact (coords a n) K hK ?_ (nd a n) (center a n) W ht hi ?_
  · have hσ (z : Extension a) (hz : w z ≤ 1) : w (conjugation a z) ≤ 1 := by
      change spectralNorm F (Extension a) (conjugation a z) ≤ 1
      rw [← spectralNorm_eq_of_equiv]
      exact hz
    intro i hi z hz hzz hzo
    have hrev : i.val < i.rev.val := by rw [Fin.val_rev]; omega
    obtain ⟨g,hg,hk,hf,hz'⟩ := exists_integral_reduction (conjugation a) (invol a) w hσ
      (i := i) (fun h => by rw [h] at hrev; exact lt_irrefl _ hrev) hrev.le hz hzz hzo
    exact ⟨⟨⟨g,hg⟩,hk⟩,hf,hz'⟩
  · intro i j hij u hu v hv
    exact orthogonal a n h i j hij u v (Module.End.mem_eigenspace_iff.mp hu)
      (Module.End.mem_eigenspace_iff.mp hv)

end Langlands.Endoscopy.UnitaryRegular
