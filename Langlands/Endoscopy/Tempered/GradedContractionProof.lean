import Langlands.Endoscopy.Tempered.GradedContractionStatement
import Langlands.Endoscopy.Tempered.WeightContractionProof
import Langlands.Endoscopy.Tempered.GradedAxesProof

/-! # Contraction in coordinates adapted to an isotropic flag -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open scoped _root_.Matrix
open _root_.Matrix
namespace GradedContraction

variable {F E ι : Type} [Field F] [Field E] [Algebra F E] [Fintype ι] [DecidableEq ι]
  {N : ℕ}

omit [DecidableEq ι] in
private theorem entries (W : ℤ → Submodule E (ι → E))
    (T : (ι → E) ≃ₗ[E] (Fin N → E)) (d : Fin N → ℤ)
    (hT : ∀ a : ℤ, ∀ v, v ∈ gradeAtLeast W a ↔ ∀ i, d i < a → T v i = 0)
    (A : Matrix ι ι E) (D : Matrix (Fin N) (Fin N) E)
    (hA : ∀ v, T (A *ᵥ v) = D *ᵥ T v) (k : ℤ) :
    A ∈ weightMaps W k ↔ ∀ i j, D i j ≠ 0 → d j + k ≤ d i := by
  constructor
  · intro h i j hij
    obtain ⟨v, hv⟩ := T.surjective (Pi.single j 1)
    have he : v ∈ gradeAtLeast W (d j) := by
      refine (hT _ _).mpr fun a ha => ?_
      rw [hv, Pi.single_eq_of_ne (show a ≠ j from fun e => ha.ne (congrArg d e))]
    by_contra! hl
    have hz := (hT _ _).mp (h (d j) v he) i hl
    rw [hA, hv, mulVec_single_one] at hz
    exact hij hz
  · intro h a v hv
    refine (hT _ _).mpr fun i hi => ?_
    rw [hA, mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hz : D i j = 0
    · rw [hz, zero_mul]
    have hj := h i j hz
    rw [(hT _ _).mp hv j (by omega), mul_zero]

private theorem action (p : Fˣ) (d : Fin N → ℤ) (A B : Matrix (Fin N) (Fin N) E)
    (h : A * weightDiagonal E p d = weightDiagonal E p d * B) (i j : Fin N) :
    A i j = (p : F) ^ (d i - d j) • B i j := by
  have he := congrArg (fun Z => Z i j) h
  change (A * weightDiagonal E p d) i j = (weightDiagonal E p d * B) i j at he
  rw [weightDiagonal, mul_diagonal, diagonal_mul] at he
  have hn : algebraMap F E ((p : F) ^ d j) ≠ 0 :=
    (map_ne_zero (algebraMap F E)).mpr (zpow_ne_zero _ (Units.ne_zero _))
  apply mul_right_cancel₀ hn
  rw [he, Algebra.smul_def, zpow_sub₀ (Units.ne_zero _), map_div₀, mul_right_comm,
    div_mul_cancel₀ _ hn]

end GradedContraction

open GradedContraction in
set_option maxHeartbeats 600000 in
theorem gradedContraction : GradedContractionStatement := by
  intro F E ι _ _ _ _ _ G Y _ H _ N r τ ε B K T C M p ha hT hk hb hm hp hM hK hd
    W ht hi ho x hx hraise hlift
  let U := fun i => (W i).map T.toLinearMap
  have hut : (⨆ i, U i) = ⊤ := by
    unfold U
    rw [← Submodule.map_iSup, ht, Submodule.map_top, LinearMap.range_eq_top]
    exact T.surjective
  have hui : iSupIndep U := LinearMap.iSupIndep_map T.toLinearMap T.injective hi
  have huo : ∀ i j, i + j ≠ 0 → ∀ v ∈ U i, ∀ w ∈ U j, B.B v w = 0 := by
    rintro i j hij _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    exact ho i j hij v hv w hw
  obtain ⟨k, d, hrev, hmid, hc⟩ := gradedAxes B K hk hb hm U hut hui huo
  obtain ⟨hD, hdiag⟩ := hd d hrev hmid
  obtain ⟨g, hg⟩ := hdiag k
  let A := B.ρ k.val
  let S := T.trans (GeneralLinearGroup.toLin A).toLinearEquiv
  let J : Matrix (Fin N) (Fin N) E ≃ₐ[F] Matrix (Fin N) (Fin N) E :=
    MulSemiringAction.toAlgEquiv F _ (ConjAct.toConjAct A)
  let D := C.trans J
  let L := D.toLinearMap.comp Y.subtype
  have hL (z : Y) : L z = A.val * C z.val * (A⁻¹).val := rfl
  have hmem (z : Y) : L z ∈ M ↔ C z.val ∈ M := by
    have hiA : (A⁻¹).val ∈ M := by
      change ((B.ρ k.val)⁻¹).val ∈ M
      rw [← map_inv]
      exact hK k⁻¹
    rw [hL]
    refine ⟨fun h => ?_, fun h => M.mul_mem (M.mul_mem (hK k) h) hiA⟩
    have h' := M.mul_mem (M.mul_mem hiA h) (hK k)
    change (A⁻¹).val * (A.val * C z.val * (A⁻¹).val) * A.val ∈ M at h'
    simpa only [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left] using h'
  have hS (a : ℤ) (v : ι → E) : v ∈ gradeAtLeast W a ↔ ∀ i, d i < a → S v i = 0 := by
    have hu : gradeAtLeast U a = (gradeAtLeast W a).map T.toLinearMap := by
      unfold gradeAtLeast U
      rw [Submodule.map_iSup]
    have e : T v ∈ gradeAtLeast U a ↔ v ∈ gradeAtLeast W a := by
      rw [hu]
      exact ⟨fun ⟨w, hw, h⟩ => T.injective h ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩
    rw [← e, hc]
    rfl
  have hentries (z : Y) (j : ℤ) :
      z.val ∈ weightMaps W j ↔ ∀ i l, L z i l ≠ 0 → d l + j ≤ d i := by
    refine entries W S d hS _ _ (fun v => ?_) j
    change A.val *ᵥ T (z.val *ᵥ v) = L z *ᵥ A.val *ᵥ T v
    rw [hT, hL, mulVec_mulVec, mulVec_mulVec, mul_assoc _ (A⁻¹).val, Units.inv_mul,
      mul_one]
  have hdiag' : D g.val.val = weightDiagonal E p d := by
    change (B.ρ k.val).val * C g.val.val * ((B.ρ k.val)⁻¹).val = _
    rw [hg, mul_assoc, Units.mul_inv, mul_one]
  have hact (z : Y) (i j : Fin N) : L (g • z) i j = (p : F) ^ (d i - d j) • L z i j := by
    apply action
    change D (g • z).val * _ = _ * D z.val
    rw [← hdiag', ← map_mul, ← map_mul, ha, mul_assoc _ (g.val⁻¹).val, Units.inv_mul, mul_one]
  have hz (i j : Fin N) (hne : L x i j ≠ 0) : d j < d i := by
    have := (hentries x 2).mp hraise i j hne
    omega
  obtain ⟨hcon, hs⟩ := weightContraction L M d p g hp hM hD hact x ((hmem _).mpr hx) hz
  refine ⟨g, (hmem _).mp hcon, fun s h => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hs s ((hmem _).mpr h)
  obtain ⟨y, hy⟩ := hlift u ((hentries u 1).mpr fun i j hij => by
    have := hu' i j hij
    omega)
  refine ⟨u, -y, (hmem _).mp hu, ?_⟩
  rw [Submodule.coe_neg, neg_mul, mul_neg, neg_sub_neg, hy]

end Langlands.Endoscopy.Tempered
