import Langlands.Covering.KazhdanPatterson.KPTraceBorderPolar

/-! # Real singular frames with prescribed singular values -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson.KPArchRadial
open Finset Matrix

variable {k : ℕ}
local notation:max "M" n:max => Matrix (Fin n) (Fin n) ℝ

/-- Orthogonal singular frames for a prescribed list of singular values. -/
structure RealSingularFrames (H : M k) (u : Fin k → ℝ) (L R : M k) : Prop where
  pos : ∀ i, 0 < u i
  left : Lᵀ * L = 1
  right : Rᵀ * R = 1
  mul : H * R = L * diagonal u
  transpose_mul : Hᵀ * L = R * diagonal u

theorem RealSingularFrames.eq {H L R : M k} {u : Fin k → ℝ} (h : RealSingularFrames H u L R) :
    H = L * diagonal u * Rᵀ := by
  rw [← h.mul, Matrix.mul_assoc, mul_eq_one_comm.mp h.right, Matrix.mul_one]

private theorem real_gram_charpoly {H : M k} {z : Fin k → ℝ}
    (h : HasSingularSquares (H.map Complex.ofReal) z) :
    (Hᵀ * H).charpoly = (diagonal z).charpoly := by
  obtain ⟨U, he⟩ := h
  have hm : (Hᵀ * H).map Complex.ofRealHom = rowGram (H.map Complex.ofReal) := by
    ext i j
    simp [rowGram, Matrix.mul_apply]
  have hd : (diagonal z).map Complex.ofRealHom = diagonal (fun i => (z i : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, hm, hd, he, charpoly_mul_comm,
    ← Matrix.mul_assoc, show U.valᴴ * U.val = 1 from U.property.1, Matrix.one_mul]

private theorem real_gram_orthogonal {H : M k} {z : Fin k → ℝ}
    (h : HasSingularSquares (H.map Complex.ofReal) z) :
    ∃ R : M k, Rᵀ * R = 1 ∧ Hᵀ * H = R * diagonal z * Rᵀ := by
  have ha : (diagonal z).IsHermitian := isHermitian_diagonal_iff.mpr fun _ => by
    simp [isSelfAdjoint_iff]
  have hb : (Hᵀ * H).IsHermitian := by
    simp [IsHermitian]
  have he := (ha.eigenvalues_eq_eigenvalues_iff hb).mpr (real_gram_charpoly h).symm
  let U := hb.eigenvectorUnitary * ha.eigenvectorUnitary⁻¹
  refine ⟨U.val, U.property.1, ?_⟩
  change Hᵀ * H = Unitary.conjStarAlgAut ℝ (M k)
    (hb.eigenvectorUnitary * ha.eigenvectorUnitary⁻¹) (diagonal z)
  rw [Unitary.conjStarAlgAut_mul_apply]
  conv_rhs => arg -1; arg -1; rw [ha.spectral_theorem, he]
  rw [← Unitary.conjStarAlgAut_mul_apply ha.eigenvectorUnitary⁻¹, inv_mul_cancel]
  simpa using hb.spectral_theorem

theorem exists_realSingularFrames {H : M k} {u : Fin k → ℝ} (hu : ∀ i, 0 < u i)
    (h : HasSingularSquares (H.map Complex.ofReal) (u ^ 2)) :
    ∃ L R, RealSingularFrames H u L R := by
  obtain ⟨R, hr, he⟩ := real_gram_orthogonal h
  let D := diagonal u
  let B := diagonal (fun i => (u i)⁻¹)
  have hd : B * D = 1 := by
    simp [B, D, diagonal_mul_diagonal, fun i => (hu i).ne']
  have hs : diagonal (u ^ 2) = D * D := by
    simp [D, diagonal_mul_diagonal, sq]
  let L := H * R * B
  have hm : H * R = L * D := by rw [show L = H * R * B from rfl, Matrix.mul_assoc, hd, Matrix.mul_one]
  have ht : Hᵀ * L = R * D := by
    unfold L
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he, Matrix.mul_assoc _ Rᵀ, hr, Matrix.mul_one, hs,
      Matrix.mul_assoc R, Matrix.mul_assoc D, mul_eq_one_comm.mp hd, Matrix.mul_one]
  refine ⟨L, R, hu, ?_, hr, hm, ht⟩
  conv_lhs => lhs; unfold L
  rw [transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ht, ← Matrix.mul_assoc Rᵀ,
    hr, Matrix.one_mul, show Bᵀ = B from diagonal_transpose _, hd]

private theorem complex_realExtendRow (t : ℝ) (v : Fin k → ℝ) (H : M k) :
    (realExtendRow t v H).map Complex.ofReal =
      extendRow t (fun i => (v i : ℂ)) (H.map Complex.ofReal) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp

/-- The simple spectral domain specifies orthogonal frames for the
bordered diagonal matrix, with the new values listed in increasing order. -/
theorem exists_realSingularFrames_border {x y v : Fin k → ℝ} {P t : ℝ}
    (hx : Function.Injective x) (hx0 : ∀ i, 0 < x i) (ht : 0 < t)
    (hp : P = t ^ 2 * ∏ i, x i ^ 2)
    (hy : y ∈ columnDomain (x ^ 2) P) (hv : columnSquares (x ^ 2) P y = v ^ 2)
    {u : Fin (k+1) → ℝ} (hu : ∀ j, 0 < u j) (he : withProduct P y = u ^ 2) :
    ∃ L R, RealSingularFrames (realExtendRow t v (diagonal x)) u L R := by
  apply exists_realSingularFrames hu
  rw [complex_realExtendRow, ← he]
  have hg : rowGram ((diagonal x).map Complex.ofReal) =
      (1 : Matrix.unitaryGroup (Fin k) ℂ).val *
        diagonal (fun i => (((x ^ 2) i : ℝ) : ℂ)) * (1 : Matrix.unitaryGroup (Fin k) ℂ).valᴴ := by
    have hd : (diagonal x).map Complex.ofReal = diagonal (fun i => (x i : ℂ)) := by
      ext i j
      by_cases h : i = j <;> simp [h]
    simp [rowGram, hd, diagonal_mul_diagonal, sq]
  have hs : columnSpectrum (x ^ 2) t (fun i => (v i : ℂ)) = withProduct P y := by
    apply columnSpectrum_eq (injective_pow_pos (n := 2) (by decide) hx hx0)
      (fun i => sq_pos_of_pos (hx0 i)) (by exact_mod_cast ht.ne') _ hy
    · rw [hv]
      ext i
      simp [Complex.normSq_ofReal, sq]
    · simpa [Complex.normSq_ofReal, sq] using hp
  rw [← hs]
  simpa using extendRow_hasSingularSquares 1 hg (t : ℂ) (fun i => (v i : ℂ))

theorem exists_realSingularFrames_border_sq {x y v : Fin k → ℝ} {P t : ℝ}
    (hx : Function.Injective x) (hx0 : ∀ i, 0 < x i) (ht : 0 < t)
    (hp : P = t * ∏ i, x i) (hy : y ∈ columnDomain x P)
    (hv : columnSquares (x ^ 2) (P ^ 2) (y ^ 2) = v ^ 2) :
    ∃ L R, RealSingularFrames (realExtendRow t v (diagonal x)) (withProduct P y) L R := by
  have hp0 : 0 < P := hp.symm ▸ mul_pos ht (prod_pos fun _ _ => hx0 _)
  exact exists_realSingularFrames_border hx hx0 ht (by rw [hp, mul_pow, prod_pow])
    ((pow_bijOn_columnDomain (n := 2) (by decide) hp0 hx0).mapsTo hy)
    hv hy.1 (withProduct_pow 2 P y)

/-- A continuous square root of the normalized polar determinant that
is positive at the zero row agrees with the positive column weight
throughout the simple spectral domain. -/
theorem realColumnWeight_of_continuous {x y v : Fin k → ℝ} {P t : ℝ}
    (hx : Function.Injective x) (hx0 : ∀ i, 0 < x i) (ht : 0 < t)
    (hp : P = t * ∏ i, x i) (hy : y ∈ columnDomain x P)
    (hv : columnSquares (x ^ 2) (P ^ 2) (y ^ 2) = v ^ 2)
    {s : (Fin k → ℝ) → ℝ} (hs : Continuous s) (hs0 : 0 < s 0)
    (hsq : ∀ w u L R, RealSingularFrames (realExtendRow t w (diagonal x)) u L R →
      (1 + L * Rᵀ).det = 2 ^ (k+1) * s w ^ 2) :
    s v = realColumnWeight x (withProduct P y) := by
  have hn : 0 < (2 : ℕ) := by decide
  have hp0 : 0 < P := hp.symm ▸ mul_pos ht (prod_pos fun _ _ => hx0 _)
  have hb := (columnSquares_bijOn (injective_pow_pos hn hx hx0) (fun i => pow_pos (hx0 i) 2)
    (pow_pos hp0 2)).comp (pow_bijOn_columnDomain hn hp0 hx0)
  have he (z) (hz : z ∈ columnDomain x P) (w : Fin k → ℝ)
      (hw : columnSquares (x ^ 2) (P ^ 2) (z ^ 2) = w ^ 2) :
      s w ^ 2 = realColumnWeight x (withProduct P z) ^ 2 := by
    obtain ⟨L, R, h⟩ := exists_realSingularFrames_border_sq hx hx0 ht hp hz hw
    apply mul_left_cancel₀ (show (2 : ℝ) ^ (k+1) ≠ 0 by positivity)
    rw [← hsq w _ _ _ h]
    exact det_one_add_border_polar hx hx0 hz.1 (columnDomain_disjoint hz)
      ((withProduct_prod (columnDomain_pos hz) P).trans hp) h.mul h.transpose_mul h.left
  have hpos (i) : 0 < v i ^ 2 := by
    change 0 < (v ^ 2) i
    rw [← hv]
    exact hb.mapsTo hy i
  have hnonneg : 0 ≤ s v := by
    by_contra! hneg
    let g := fun a : ℝ => s (a • v)
    have hg : Continuous g := hs.comp (continuous_id.smul continuous_const)
    have hz : 0 ∈ Set.Icc (g 1) (g 0) := by simpa [g] using And.intro hneg.le hs0.le
    obtain ⟨a, -, ha⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num) hg.continuousOn hz
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp [g, hs0.ne'] at ha
    have hw : ∀ i, 0 < ((a • v) ^ 2) i := fun i => by
      simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, mul_pow]
      exact mul_pos (sq_pos_of_ne_zero ha0) (hpos i)
    obtain ⟨z, hz, hzw⟩ := hb.surjOn hw
    have hgt := he z hz _ hzw
    change s (a • v) = 0 at ha
    rw [ha, zero_pow hn.ne'] at hgt
    exact (sq_pos_of_pos (realColumnWeight_pos hx0 hz.1)).ne hgt
  exact (sq_eq_sq₀ hnonneg (realColumnWeight_pos hx0 hy.1).le).mp (he y hy v hv)

end Langlands.KazhdanPatterson.KPArchRadial
