import Langlands.Endoscopy.Generic.SignedNilContraction
import Langlands.Endoscopy.Generic.SignedTraceProof
import Langlands.Endoscopy.Generic.SkewTripleProof
import Langlands.Endoscopy.Tempered.GradedContractionProof
import Langlands.Endoscopy.Tempered.RelativeWeightsProof
import Langlands.Endoscopy.Classical.UnitaryIwasawaProof
import Langlands.Analysis.UltrametricMatrixPower

/-! # Signed gradings and contraction on the entrywise unit lattice -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.Matrix QuasiSplitUnitary Tempered Shimura.KottwitzDual
open scoped _root_.Matrix _root_.Matrix.Norms.Elementwise _root_.Topology
universe h

namespace SignedGrading

variable {F E : Type} [Field F] [Field E] [Algebra F E]
  (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ)

def coords : IsotropicFlagCoordinates (groupOf σ n) E n (n/2)
    (UnitaryGroup.ringInvo σ.toAlgHom
      (involutive_of_mul_self _ hσ)) (formSign n) where
  ρ := (groupOf σ n).subtype
  B := signedForm σ hσ
  size := by omega
  axis i _ x := by rw [signedForm_single_left]; simp
  invariant g x y := (mem_groupOf_iff_signedForm _ hσ g.val).mp g.property x y

theorem nd : (coords σ hσ n).B.Nondegenerate := by
  intro x hx
  funext i
  have he := hx (Pi.single i.rev 1)
  change signedForm σ hσ x _ = 0 at he
  simpa [signedForm_single_right] using he

theorem center (z : Fin n → E) (hz : (coords σ hσ n).B z z = 0)
    (h : ∀ j : Fin n, j.val < n/2 → z j = 0 ∧ z j.rev = 0) : z = 0 := by
  have aux (i : Fin n) (hi : i ≠ i.rev) : z i = 0 := by
    by_cases hk : i.val < n/2
    · exact (h i hk).1
    have he : i.val ≠ i.rev.val := fun h => hi (Fin.ext h)
    rw [Fin.val_rev] at he
    simpa only [Fin.rev_rev] using (h i.rev (by rw [Fin.val_rev]; omega)).2
  funext i
  by_cases hi : i = i.rev
  · change signedForm σ hσ z z = 0 at hz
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

include hσ in
private theorem torus (p : Fˣ) (d : Fin n → ℤ) (hd : ∀ i, d i.rev = -d i) :
    ∃ u : groupOf σ n, u.val.val = weightDiagonal E p d := by
  let b := fun i => algebraMap F E ((p : F) ^ d i)
  have hb (i : Fin n) : b i ≠ 0 :=
    (map_ne_zero (algebraMap F E)).mpr (zpow_ne_zero _ (Units.ne_zero _))
  let u : (Matrix (Fin n) (Fin n) E)ˣ := {
    val := diagonal b
    inv := diagonal fun i => (b i)⁻¹
    val_inv := by rw [diagonal_mul_diagonal]; simp only [mul_inv_cancel₀ (hb _), diagonal_one]
    inv_val := by rw [diagonal_mul_diagonal]; simp only [inv_mul_cancel₀ (hb _), diagonal_one] }
  refine ⟨⟨u, ?_⟩, rfl⟩
  rw [mem_groupOf_iff_signedForm _ hσ]
  intro x y
  rw [signedForm_apply, signedForm_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrev : σ (b i.rev) = (b i)⁻¹ := by
    unfold b
    rw [AlgEquiv.commutes, hd, _root_.zpow_neg, map_inv₀]
  change (diagonal b *ᵥ x) i * (_ * σ ((diagonal b *ᵥ y) i.rev)) = _
  rw [mulVec_diagonal, mulVec_diagonal, map_mul, hrev]
  calc
    _ = (b i * (b i)⁻¹) * (x i * ((-1) ^ i.val * σ (y i.rev))) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (hb i), one_mul]

theorem reduces (w : Valuation E NNReal)
    (hO : ∀ z, w z ≤ 1 → w (σ z) ≤ 1) :
    (coords σ hσ n).ReducesLines
      ((GeneralLinearGroup.integralSubgroup (Fin n) w.integer).comap
        (groupOf σ n).subtype) := by
  intro i hi z hz hzz hzo
  have hrev : i.val < i.rev.val := by rw [Fin.val_rev]; omega
  obtain ⟨g,hg,hk,hf,hz'⟩ := exists_integral_reduction σ hσ w hO
    (i := i) (fun h => by rw [h] at hrev; exact lt_irrefl _ hrev) hrev.le hz hzz hzo
  exact ⟨⟨⟨g,hg⟩,hk⟩,hf,hz'⟩

theorem orthogonal [CharZero E] (h : Matrix (Fin n) (Fin n) E)
    (hh : signedAdjoint σ n h = -h)
    (i j : ℤ) (hij : i+j ≠ 0) (u v : Fin n → E)
    (hu : h *ᵥ u = (i : E) • u) (hv : h *ᵥ v = (j : E) • v) :
    (coords σ hσ n).B u v = 0 := by
  let J := signedAntidiagonal n E
  have hJ : Jᵀ * J = 1 := signedAntidiagonal_transpose_mul n E
  change J * (σ.mapMatrix h)ᵀ * Jᵀ = -h at hh
  have ht := congrArg (fun a => aᵀ * J) hh
  simp only [transpose_mul, transpose_transpose, transpose_neg, neg_mul, mul_assoc, hJ,
    mul_one] at ht
  have hform : hᵀ * J + J * σ.mapMatrix h = 0 := by rw [ht, add_neg_cancel]
  have hv' : σ.mapMatrix h *ᵥ (σ ∘ v) = (j : E) • (σ ∘ v) := by
    funext k
    change (h.map σ.toRingHom *ᵥ (σ.toRingHom ∘ v)) k = _
    rw [← RingHom.map_mulVec, hv]
    simp [Function.comp_def]
  have hs := congrArg (fun M : Matrix (Fin n) (Fin n) E => u ⬝ᵥ (M *ᵥ (σ ∘ v))) hform
  simp only [add_mulVec, dotProduct_add, zero_mulVec, dotProduct_zero, ← mulVec_mulVec] at hs
  rw [dotProduct_mulVec, vecMul_transpose, hu, hv', mulVec_smul, smul_dotProduct,
    dotProduct_smul, ← add_smul, ← Int.cast_add, smul_eq_mul] at hs
  exact (mul_eq_zero.mp hs).resolve_left (Int.cast_ne_zero.mpr hij)

variable [CharZero F] [FiniteDimensional F E] (Y : Submodule F (Matrix (Fin n) (Fin n) E))
  (hY : ∀ v, v ∈ Y ↔ signedAdjoint σ n v = -v)

include hσ hY

theorem comm (z) (hz : z ∈ Y) (y) (hy : y ∈ Y) : z * y - y * z ∈ Y := by
  have hm := (signedTrace σ hσ n).2.1
  rw [hY, map_sub, hm, hm, (hY _).mp hz, (hY _).mp hy, neg_mul_neg, neg_mul_neg, neg_sub]

theorem nondegenerate (z) (hz : z ∈ Y)
    (ht : ∀ y ∈ Y, Algebra.trace F E (z * y).trace = 0) : z = 0 := by
  let S := signedAdjoint σ n
  let B := signedTraceForm F E n
  obtain ⟨-,-,hI,-,-,-,hn,hb,-⟩ := signedTrace σ hσ n
  apply hn.1
  intro v
  have hsk : v - S v ∈ Y := by
    rw [hY, map_sub, show signedAdjoint σ n (S v) = v from hI v, neg_sub]
  have h0 : B z (v - S v) = 0 := ht _ hsk
  have h1 : B z (S v) = -B z v := by
    have he : B (S z) (S v) = B z v := hb z v
    rw [show S z = -z from (hY z).mp hz, map_neg, LinearMap.neg_apply] at he
    simpa only [neg_neg] using congrArg Neg.neg he
  rw [map_sub, h1, sub_neg_eq_add, ← two_smul F] at h0
  exact (smul_eq_zero.mp h0).resolve_left two_ne_zero

theorem triple (x : Y) (hx : IsNilpotent x.val) :
    ∃ h f : Y, x.val * f.val - f.val * x.val = h.val ∧
      h.val * x.val - x.val * h.val = (2 : F) • x.val ∧
      h.val * f.val - f.val * h.val = -((2 : F) • f.val) := by
  let N := Matrix (Fin n) (Fin n) E
  let S := signedAdjoint σ n
  let tr : N →ₗ[F] F := signedTraceForm F E n 1
  obtain ⟨h1,hm,hI,-,-,-,hn,-⟩ := signedTrace σ hσ n
  have htr (u : N) : tr u = Algebra.trace F E (Matrix.trace u) := by
    change Algebra.trace F E (Matrix.trace (1 * u)) = _
    rw [one_mul]
  have hc (u v : N) : tr (u * v) = tr (v * u) := by rw [htr, htr, Matrix.trace_mul_comm]
  have hz (u : N) (hu : IsNilpotent u) : tr u = 0 := by
    rw [htr, (Matrix.isNilpotent_trace_of_isNilpotent hu).eq_zero, map_zero]
  have hsep (u : N) (hu : ∀ v, tr (u * v) = 0) : u = 0 := by
    apply hn.1
    intro v
    exact (htr _).symm.trans (hu v)
  have hmem (v : N) : S v * 1 + 1 * v = 0 ↔ v ∈ Y := by
    rw [mul_one, one_mul, add_eq_zero_iff_eq_neg, hY]
  obtain ⟨h,f,hh,hf,-,hxf,hhx,hhf⟩ := skewTriple 1 S tr isUnit_one hm hI (.inl h1)
    hc hz hsep x.val hx ((hmem _).mpr x.property)
  exact ⟨⟨h,(hmem _).mp hh⟩,⟨f,(hmem _).mp hf⟩,hxf,hhx,hhf⟩

/-- Conjugation on any subspace identified with the full skew space. -/
@[instance_reducible] def conjugation (hσ : σ * σ = 1)
    (hY : ∀ v, v ∈ Y ↔ signedAdjoint σ n v = -v) : MulAction (groupOf σ n) Y where
  smul g y := ⟨g.val.val * y.val * (g.val⁻¹).val, by
    obtain ⟨-,hm,-,-,ht,-⟩ := signedTrace σ hσ n
    have hg := (mem_groupOf_iff_fixed σ hσ g.val).mp g.property
    rw [hY, hm, hm, (hY _).mp y.property, ht, ht, map_inv, hg, inv_inv, neg_mul,
      mul_neg, mul_assoc]⟩
  one_smul y := Subtype.ext (by
    change (1 : Matrix (Fin n) (Fin n) E) * y.val * ((1 : GeneralLinear n E)⁻¹).val = _
    simp)
  mul_smul g k y := Subtype.ext (by
    change (g.val * k.val).val * y.val * ((g.val * k.val)⁻¹).val =
      g.val.val * (k.val.val * y.val * (k.val⁻¹).val) * (g.val⁻¹).val
    simp only [_root_.mul_inv_rev, Units.val_mul, mul_assoc])

end SignedGrading

open SignedGrading Filter

set_option maxHeartbeats 1600000 in
theorem signedNilContraction : SignedNilContractionStatement.{h} := by
  intro F _ _ _ _ E _ _ _ _ _ T _ _ _ H _ _ σ hσ n ι i hfix hi hr ha
  let N := Matrix (Fin n) (Fin n) E
  let w := NormedField.valuation (K := E)
  let M : Subring N := w.integer.matrix
  let L := M.toAddSubgroup.comap i.toAddMonoidHom
  have hL (v : T) : v ∈ L ↔ ∀ a b, ‖i v a b‖ ≤ 1 := Iff.rfl
  have heq : (L : Set T) = i ⁻¹' Metric.closedBall (0 : N) 1 := by
    ext v
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff zero_le_one]
    exact hL v
  let _ : IsUltrametricDist N := UltrametricMatrix.isUltrametricDist
  let _ : ProperSpace N := FiniteDimensional.proper F N
  have hi' := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨L,hL,?_,?_,?_⟩
  · rw [heq]
    exact (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).preimage hi'.continuous
  · rw [heq]
    exact hi'.isCompact_preimage (isCompact_closedBall _ _)
  intro p hp v hv hn
  let G := groupOf σ n
  let Y := LinearMap.range i
  have hY : ∀ z, z ∈ Y ↔ signedAdjoint σ n z = -z := hr
  let _ : MulAction G Y := SignedGrading.conjugation σ n Y hσ hY
  let x : Y := ⟨i v, v, rfl⟩
  let K := (GeneralLinearGroup.integralSubgroup (Fin n) w.integer).comap G.subtype
  have hO (z : E) (hz : w z ≤ 1) : w (σ z) ≤ 1 := by
    change ‖z‖ ≤ 1 at hz
    change ‖σ z‖ ≤ 1
    rw [NormedAlgebra.norm_eq_spectralNorm F, ← spectralNorm_eq_of_equiv,
      ← NormedAlgebra.norm_eq_spectralNorm]
    exact hz
  have hp' := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hp
  have hinj : Function.Injective fun j : ℤ => (p : F) ^ j := by
    intro a b hab
    apply (zpow_right_strictAnti₀ (norm_pos_iff.mpr (Units.ne_zero p)) hp').injective
    simpa only [norm_zpow] using congrArg norm hab
  have hM (z : N) (hz : z ∈ M) : (p : F) • z ∈ M := by
    have hpm : algebraMap F E (p : F) ∈ w.integer := by
      change ‖algebraMap F E (p : F)‖ ≤ 1
      rw [norm_algebraMap']
      exact hp'.le
    intro a b
    rw [Matrix.smul_apply, Algebra.smul_def]
    exact w.integer.mul_mem hpm (hz a b)
  obtain ⟨h,f,hxf,hhx,hhf⟩ := triple σ hσ n Y hY x hn
  let W := fun j : ℤ => Module.End.eigenspace h.val.mulVecLin (j : E)
  obtain ⟨ht,hind,hz,-,hy⟩ := relativeWeights Y (Algebra.trace F E)
    (comm σ hσ n Y hY) (nondegenerate σ hσ n Y hY) x h f hn hxf hhx hhf
  obtain ⟨g,hg,hlift⟩ := gradedContraction G Y (coords σ hσ n) K (LinearEquiv.refl E _)
    (AlgEquiv.refl (R := F) (A₁ := N)) M p (fun _ _ => rfl) (fun _ _ => rfl)
    (reduces σ hσ n w hO) (nd σ hσ n) (center σ hσ n) hinj hM (fun k => k.property.1)
    (by
      intro d hd _
      constructor
      · intro t a b
        by_cases hab : a = b
        · subst b
          rw [degreeProjector, diagonal_apply_eq]
          split
          · exact w.integer.one_mem
          · exact w.integer.zero_mem
        · rw [degreeProjector, diagonal_apply_ne _ hab]
          exact w.integer.zero_mem
      · intro k
        obtain ⟨u, hu⟩ := SignedGrading.torus σ hσ n p d hd
        refine ⟨k.val⁻¹ * u * k.val, ?_⟩
        change k.val.val.val * ((k.val.val⁻¹).val * u.val.val * k.val.val.val) =
          weightDiagonal E p d * k.val.val.val
        rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, hu]) W ht hind
    (by
      intro a b hab u hu z hz'
      exact orthogonal σ hσ n h.val ((hY _).mp h.property) a b hab u z
        (Module.End.mem_eigenspace_iff.mp hu) (Module.End.mem_eigenspace_iff.mp hz')) x hv hz
    (by
      intro z hpos
      obtain ⟨y,hy',-,heq'⟩ := hy 1 (by decide) z.val z.property hpos
      exact ⟨⟨y,hy'⟩,heq'⟩)
  obtain ⟨j,hj⟩ := hfix g.val ((mem_groupOf_iff_fixed σ hσ g.val).mp g.property)
  refine ⟨j,?_,?_⟩
  · change i ((↑(p⁻¹) : F) • j • v) ∈ M
    rw [map_smul, ha, hj]
    exact hg
  · intro s hs
    obtain ⟨u,y,hu,hy'⟩ := hlift ⟨i s,s,rfl⟩ hs
    obtain ⟨u',hu'⟩ := u.property
    obtain ⟨y',hy''⟩ := y.property
    refine ⟨u',y',?_,?_⟩
    · change i (u' - j⁻¹ • s) ∈ M
      rw [map_sub, hu', ha, map_inv, hj]
      exact hu
    · rw [hu',hy'']
      exact hy'

end Langlands.Endoscopy.Generic
