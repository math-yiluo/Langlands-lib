import Langlands.Shimura.Unitary.SignatureSimilitudeFrame
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Normal representatives of semisimple rank-one signature similitudes -/

noncomputable section

open Matrix Polynomial
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Shimura

variable {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "J" => signatureMatrix n (n - 1)

private abbrev coordinate (i : Fin n) : Fin n → ℂ := Pi.single i 1

private theorem similitudeFrameGram_eq_sub_vecMulVec {c : ℝ} {d : Fin n → ℂ}
    {a b : Fin n} (hab : a ≠ b) (ha : Complex.normSq (d a) ≠ c)
    (hb : Complex.normSq (d b) ≠ c)
    (hpair : ∀ i, Complex.normSq (d i) ≠ c → i = a ∨ i = b) :
    similitudeFrameGram c d = 1 - vecMulVec (coordinate a - coordinate b)
      (star (coordinate a - coordinate b)) := by
  have hself {i : Fin n} (hia : i ≠ a) (hib : i ≠ b) : Complex.normSq (d i) = c := by
    by_contra hi
    exact (hpair i hi).elim hia hib
  ext i j
  by_cases hia : i = a
  · subst i
    by_cases hja : j = a
    · subst j
      simp [similitudeFrameGram, ha, hab, vecMulVec_apply, coordinate, Pi.sub_apply]
    · by_cases hjb : j = b
      · subst j
        simp [similitudeFrameGram, ha, hb, hab, hab.symm, vecMulVec_apply, coordinate,
          Pi.sub_apply]
      · simp [similitudeFrameGram, ha, hab, hja, Ne.symm hja, hjb, hself hja hjb,
          vecMulVec_apply, coordinate, Pi.sub_apply]
  · by_cases hib : i = b
    · subst i
      by_cases hja : j = a
      · subst j
        simp [similitudeFrameGram, hb, ha, hab, hab.symm, vecMulVec_apply, coordinate,
          Pi.sub_apply]
      · by_cases hjb : j = b
        · subst j
          simp [similitudeFrameGram, hb, hab.symm, vecMulVec_apply, coordinate, Pi.sub_apply]
        · simp [similitudeFrameGram, hb, hab.symm, hja, hjb, Ne.symm hjb, hself hja hjb,
            vecMulVec_apply, coordinate, Pi.sub_apply]
    · simp [similitudeFrameGram, hself hia hib, hia, hib, Matrix.one_apply, vecMulVec_apply,
        coordinate, Pi.sub_apply, Pi.single_apply]

private theorem signatureMatrix_eq_sub_vecMulVec (hn : 0 < n) :
    let l : Fin n := ⟨n - 1, by omega⟩
    J = 1 - (2 : ℂ) • vecMulVec (coordinate l) (star (coordinate l)) := by
  dsimp only
  let l : Fin n := ⟨n - 1, by omega⟩
  change J = 1 - (2 : ℂ) • vecMulVec (coordinate l) (star (coordinate l))
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hil : i = l
    · subst i
      simp [signatureMatrix, l, vecMulVec_apply, coordinate]
      norm_num
    · have hlt : i.val < n - 1 := by
        have hne : i.val ≠ n - 1 := fun h => hil (Fin.ext h)
        omega
      simp [signatureMatrix, hlt, hil, vecMulVec_apply, coordinate]
  · by_cases hil : i = l
    · subst i
      simp [signatureMatrix, hij, Ne.symm hij, vecMulVec_apply, coordinate]
    · simp [signatureMatrix, hij, hil, vecMulVec_apply, coordinate, Pi.single_apply]

private theorem exists_unitary_column (l : Fin n) (v : EuclideanSpace ℂ (Fin n))
    (hv : ‖v‖ = 1) :
    ∃ W : Matrix.unitaryGroup (Fin n) ℂ, (W : M) *ᵥ coordinate l = v.ofLp := by
  let f : Fin n → EuclideanSpace ℂ (Fin n) := fun _ => v
  let s : Set (Fin n) := {l}
  have hf : Orthonormal ℂ (s.domRestrict f) := by
    apply (orthonormal_iff_ite).2
    intro i j
    have hij : i = j := Subtype.ext
      ((Set.mem_singleton_iff.mp i.property).trans (Set.mem_singleton_iff.mp j.property).symm)
    rw [ite_eq_left hij]
    exact inner_self_eq_one_of_norm_eq_one hv
  obtain ⟨B, hB⟩ := hf.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  let std := EuclideanSpace.basisFun (Fin n) ℂ
  refine ⟨⟨std.toBasis.toMatrix B, std.toMatrix_orthonormalBasis_mem_unitary B⟩, ?_⟩
  funext i
  rw [mulVec_single_one, col_apply]
  change std.toBasis.toMatrix B i l = _
  rw [Module.Basis.toMatrix_apply, hB l (Set.mem_singleton _)]
  rfl

private theorem exists_unitary_congr_frameGram {c : ℝ} {d : Fin n → ℂ}
    {a b : Fin n} (hab : a ≠ b) (ha : Complex.normSq (d a) ≠ c)
    (hb : Complex.normSq (d b) ≠ c)
    (hpair : ∀ i, Complex.normSq (d i) ≠ c → i = a ∨ i = b) :
    ∃ W : Matrix.unitaryGroup (Fin n) ℂ, (W : M) * J * (W : M)ᴴ = similitudeFrameGram c d := by
  have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
  let l : Fin n := ⟨n - 1, by omega⟩
  let w : Fin n → ℂ := coordinate a - coordinate b
  let x : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 w
  let r : ℝ := ‖x‖
  have hr₂ : r ^ 2 = 2 := by
    rw [show r ^ 2 = ‖x‖ ^ 2 by rfl, EuclideanSpace.norm_sq_eq]
    change (∑ i, ‖w i‖ ^ 2) = 2
    have h (i : Fin n) : ‖w i‖ ^ 2 =
        ((Pi.single a 1 : Fin n → ℝ) + (Pi.single b 1 : Fin n → ℝ)) i := by
      by_cases hia : i = a
      · subst i
        simp [w, hab]
      · by_cases hib : i = b
        · subst i
          simp [w, hab.symm]
        · simp [w, hia, hib]
    simp_rw [h, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single']
    norm_num
  have hr : 0 < r := by
    have hnn : 0 ≤ r := norm_nonneg x
    by_contra! h
    rw [le_antisymm h hnn] at hr₂
    norm_num at hr₂
  let z : ℂ := ((r⁻¹ : ℝ) : ℂ)
  let v : EuclideanSpace ℂ (Fin n) := z • x
  have hv : ‖v‖ = 1 := by
    simp only [v, norm_smul, z, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hr.le), ← show r = ‖x‖ by rfl]
    exact inv_mul_cancel₀ hr.ne'
  obtain ⟨W, hW⟩ := exists_unitary_column l v hv
  have hW' : (W : M) *ᵥ coordinate l = z • w := hW
  have hs : (star (coordinate l)) ᵥ* (W : M)ᴴ = star (z • w) := by
    rw [← star_mulVec, hW']
  have hu : (W : M) * (W : M)ᴴ = 1 := Unitary.coe_mul_star_self W
  have hz : star z = z := by simp [z]
  have hz₂ : (2 : ℂ) * (z * z) = 1 := by
    have h : (2 : ℝ) * (r⁻¹ * r⁻¹) = 1 := by
      rw [← hr₂, sq, mul_mul_mul_comm, mul_inv_cancel₀ hr.ne', one_mul]
    dsimp only [z]
    exact_mod_cast h
  refine ⟨W, ?_⟩
  rw [signatureMatrix_eq_sub_vecMulVec hn, mul_sub, sub_mul, mul_one, hu,
    mul_smul_comm, smul_mul_assoc, mul_vecMulVec, vecMulVec_mul, hW', hs,
    similitudeFrameGram_eq_sub_vecMulVec hab ha hb hpair]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Pi.star_apply, star_mul, hz]
  calc
    2 * (z * w i * (star (w j) * z)) = (2 * (z * z)) * (w i * star (w j)) := by ring
    _ = _ := by rw [hz₂, one_mul]

/-- A nonelliptic semisimple similitude of signature `(n - 1, 1)` can be conjugated
to a Euclidean normal matrix by a signature unitary matrix. -/
def SignatureRankOneNonEllipticNormalRepresentativeStatement : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (c : ℝ), c ≠ 0 →
    Aᴴ * signatureMatrix n (n - 1) * A = (c : ℂ) • signatureMatrix n (n - 1) →
    Module.End.IsSemisimple A.toLin' →
    (∃ z ∈ A.charpoly.roots, Complex.normSq z ≠ c) →
    ∃ q : signatureUnitary n (n - 1), IsStarNormal ((q⁻¹).val.val * A * q.val.val)

theorem signatureRankOneNonEllipticNormalRepresentative :
    SignatureRankOneNonEllipticNormalRepresentativeStatement := by
  intro n A c hc hA hss hoff
  have hr : n ≤ n - 1 + 1 := by omega
  obtain ⟨U₀, d, hU₀⟩ := exists_eigenframe_of_isSemisimple A hss
  obtain ⟨z, hz, hzoff⟩ := hoff
  obtain ⟨a, ha⟩ := exists_eq_of_mem_charpoly_roots U₀ hU₀ hz
  have haoff : Complex.normSq (d a) ≠ c := ha ▸ hzoff
  obtain ⟨U, hU, hGram⟩ := exists_similitudeFrame hr hc hA U₀ hU₀ (Or.inr ⟨a, haoff⟩)
  obtain ⟨b, hba, hboff, _, _, hpair⟩ := exists_hyperbolic_partner hr hc hA U hU haoff
  obtain ⟨W, hW⟩ := exists_unitary_congr_frameGram hba.symm haoff hboff hpair
  let V := Unitary.toUnits W
  let S := signatureMatrix n (n - 1)
  let Wm : Matrix (Fin n) (Fin n) ℂ := W
  have hV : (V⁻¹).valᴴ * S * (V⁻¹).val = similitudeFrameGram c d := by
    change (Wmᴴ)ᴴ * S * Wmᴴ = _
    rwa [conjTranspose_conjTranspose]
  let q := U * V
  have hq : q ∈ signatureUnitary n (n - 1) := by
    simpa only [inv_inv, q] using mem_signatureUnitary_of_gram_eq V⁻¹ U (hGram.trans hV.symm)
  refine ⟨⟨q, hq⟩, ?_⟩
  have hdiag : (U⁻¹).val * (A * U.val) = diagonal d := by
    rw [hU, ← mul_assoc, U.inv_mul, one_mul]
  change IsStarNormal ((V⁻¹).val * (U⁻¹).val * A * (U.val * V.val))
  let T := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) W
  have hconj : (V⁻¹).val * (U⁻¹).val * A * (U.val * V.val) =
      T.symm (diagonal d) := by
    calc
      (V⁻¹).val * (U⁻¹).val * A * (U.val * V.val) =
          (V⁻¹).val * ((U⁻¹).val * (A * U.val)) * V.val := by simp only [mul_assoc]
      _ = _ := by
        rw [hdiag]
        exact (Unitary.conjStarAlgAut_symm_apply W (diagonal d)).symm
  have hd : Commute (star (diagonal d)) (diagonal d) := by
    change (diagonal d)ᴴ * diagonal d = diagonal d * (diagonal d)ᴴ
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  rw [hconj]
  exact ⟨by simpa only [map_star] using hd.map T.symm⟩

end Langlands.Shimura
