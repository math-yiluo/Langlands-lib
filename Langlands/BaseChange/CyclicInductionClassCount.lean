import Langlands.BaseChange.CyclicInductionGaloisConjugacy

/-!
# The classes of `GL_m(E)` in a regular elliptic class of `GL_{md}(F)`

Let `E/F` be a cyclic extension of degree `d` with generator `σ`, `b` an `F`-basis of `E` and
`ι = restrictionEmbedding b m : GL_m(E) → GL_{md}(F)`.

* If the characteristic polynomial of `ι s` is irreducible over `F`, that of `s` is irreducible
  over `E` (`irreducible_charpoly_of_restrictionEmbedding`).
* If `ι s` is regular semisimple and `m > 0`, the characteristic polynomials of the Galois
  conjugates `σ^i(s)`, `0 ≤ i < d`, are pairwise distinct
  (`eq_of_charpoly_entrywiseAut_pow_eq`).

With `exists_conj_entrywiseAut_of_restriction_conj` and `restrictionEmbedding_entrywiseAut`,
this shows that the `GL_m(E)`-classes whose image under `ι` is conjugate to a regular elliptic
`ι s` are exactly the `d` pairwise distinct classes of the `σ^i(s)` (Henniart–Herb 1995, 7.7,
printed p. 168). See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open _root_.Polynomial Langlands.JacquetLanglands

universe u v

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
variable {σ : E ≃ₐ[F] E} {d m : ℕ}

/-- The product of the Galois conjugates `σ^i(R)`, `0 ≤ i < d`, of a polynomial `R` over `E`
has its coefficients in `F`. -/
theorem prod_map_pow_mem_lifts (h : IsCyclicAlgebra σ d) (R : E[X]) :
    (∏ i : Fin d, R.map ((σ ^ (i : ℕ) : E ≃ₐ[F] E) : E →+* E)) ∈ lifts (algebraMap F E) := by
  classical
  let : FiniteDimensional F E := h.1
  set N := ∏ i : Fin d, R.map ((σ ^ (i : ℕ) : E ≃ₐ[F] E) : E →+* E) with hNdef
  have hN : N = ∏ τ : E ≃ₐ[F] E, R.map (τ : E →+* E) :=
    Fintype.prod_equiv (cyclicEmbeddings h) _ _ (fun _ => rfl)
  have hfix : N.map (σ : E →+* E) = N := by
    rw [hN, Polynomial.map_prod]
    have hcomp (τ : E ≃ₐ[F] E) :
        (R.map (τ : E →+* E)).map (σ : E →+* E) = R.map ((σ * τ : E ≃ₐ[F] E) : E →+* E) := by
      rw [Polynomial.map_map]
      rfl
    simp only [hcomp]
    exact Fintype.prod_equiv (Equiv.mulLeft σ) _ _ (fun _ => rfl)
  rw [lifts_iff_coeff_lifts]
  intro n
  have hc : (σ : E →+* E) (N.coeff n) = N.coeff n := by
    have := congrArg (fun p : E[X] => p.coeff n) hfix
    simpa only [coeff_map] using this
  obtain ⟨a, ha⟩ := h.2.2.2.2 (N.coeff n) hc
  exact ⟨a, ha⟩

/-- If the characteristic polynomial of `ι s` is irreducible over `F`, then the characteristic
polynomial of `s` is irreducible over `E`. A monic irreducible factor `R` of the characteristic
polynomial `P` of `s` has a norm `∏ σ^i(R)` with coefficients in `F` dividing the characteristic
polynomial of `ι s`, which is `∏ σ^i(P)`; irreducibility forces equal degrees, so `R = P`. -/
theorem irreducible_charpoly_of_restrictionEmbedding (h : IsCyclicAlgebra σ d)
    (b : Module.Basis (Fin d) F E) {s : GeneralLinear m E}
    (hirr : Irreducible
      (restrictionEmbedding b m s : Matrix (Fin (m * d)) (Fin (m * d)) F).charpoly) :
    Irreducible (s : Matrix (Fin m) (Fin m) E).charpoly := by
  classical
  set P := (s : Matrix (Fin m) (Fin m) E).charpoly with hPdef
  set Q := (restrictionEmbedding b m s : Matrix (Fin (m * d)) (Fin (m * d)) F).charpoly
    with hQdef
  have hQ : Q.map (algebraMap F E) =
      ∏ i : Fin d, P.map ((σ ^ (i : ℕ) : E ≃ₐ[F] E) : E →+* E) := by
    rw [hQdef, charpoly_restrictionEmbedding_map h b s]
    simp only [charpoly_entrywiseAut, hPdef]
  have hd : 0 < d := h.pos
  have hPdeg : P.natDegree = m := by
    rw [hPdef, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hQdeg : Q.natDegree = m * d := by
    rw [hQdef, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · exfalso
      have h1 : Q = 1 := (Monic.natDegree_eq_zero (Matrix.charpoly_monic _)).mp
        (by rw [hQdeg, hm, zero_mul])
      exact hirr.not_isUnit (h1 ▸ isUnit_one)
    · exact hm
  have hPu : ¬ IsUnit P := fun hu => by
    have := natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨R, hRm, hRi, hRP⟩ := exists_monic_irreducible_factor P hPu
  have hRmap (i : Fin d) : (R.map ((σ ^ (i : ℕ) : E ≃ₐ[F] E) : E →+* E)).Monic := hRm.map _
  set N := ∏ i : Fin d, R.map ((σ ^ (i : ℕ) : E ≃ₐ[F] E) : E →+* E) with hNdef
  have hNm : N.Monic := monic_prod_of_monic _ _ (fun i _ => hRmap i)
  have hNdeg : N.natDegree = d * R.natDegree := by
    rw [hNdef, natDegree_prod_of_monic _ _ (fun i _ => hRmap i)]
    have hdeg (i : Fin d) : (R.map ((σ ^ (i : ℕ) : E ≃ₐ[F] E) : E →+* E)).natDegree =
        R.natDegree :=
      natDegree_map_eq_of_injective (((σ ^ (i : ℕ) : E ≃ₐ[F] E) : E →+* E).injective) R
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨R₀, hR₀map, hR₀deg, hR₀m⟩ :=
    lifts_and_natDegree_eq_and_monic (prod_map_pow_mem_lifts h R) hNm
  have hdvd : R₀ ∣ Q := by
    rw [← map_dvd_map' (algebraMap F E), hR₀map, hQ]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => Polynomial.map_dvd _ hRP)
  obtain ⟨T, hT⟩ := hdvd
  have hRdeg0 : 0 < R.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hRi)
  rcases hirr.isUnit_or_isUnit hT with hu | hu
  · exfalso
    have h1 := hR₀m.eq_one_of_isUnit hu
    have h0 : R₀.natDegree = 0 := by rw [h1, natDegree_one]
    rw [hR₀deg, hNdeg] at h0
    have : 0 < d * R.natDegree := Nat.mul_pos hd hRdeg0
    omega
  · have hTdeg : T.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    have hQR : Q.natDegree = R₀.natDegree := by
      rw [hT, natDegree_mul hR₀m.ne_zero hu.ne_zero, hTdeg, add_zero]
    rw [hQdeg, hR₀deg, hNdeg, mul_comm m d] at hQR
    have hRdeg : R.natDegree = m := (Nat.eq_of_mul_eq_mul_left hd hQR).symm
    have hRP' : P = R := eq_of_monic_of_dvd_of_natDegree_le hRm (Matrix.charpoly_monic _) hRP
      (by rw [hPdeg, hRdeg])
    rw [hRP']
    exact hRi

/-- If `ι s` is regular semisimple and `m > 0`, the characteristic polynomials of the Galois
conjugates `σ^i(s)`, `0 ≤ i < d`, are pairwise distinct: they are factors of the separable
characteristic polynomial of `ι s`, and a repeated factor of positive degree would contradict
separability. -/
theorem eq_of_charpoly_entrywiseAut_pow_eq (h : IsCyclicAlgebra σ d)
    (b : Module.Basis (Fin d) F E) (hm : 0 < m) {s : GeneralLinear m E}
    (hs : IsRegularSemisimple (restrictionEmbedding b m s)) {i j : Fin d}
    (hij : (entrywiseAut (σ ^ (i : ℕ)) m s : Matrix (Fin m) (Fin m) E).charpoly =
      (entrywiseAut (σ ^ (j : ℕ)) m s : Matrix (Fin m) (Fin m) E).charpoly) : i = j := by
  classical
  by_contra hne
  set P : Fin d → E[X] := fun k =>
    (entrywiseAut (σ ^ (k : ℕ)) m s : Matrix (Fin m) (Fin m) E).charpoly with hPdef
  have hS : (∏ k, P k).Separable := by
    rw [hPdef, ← charpoly_restrictionEmbedding_map h b]
    exact (show (restrictionEmbedding b m s :
      Matrix (Fin (m * d)) (Fin (m * d)) F).charpoly.Separable from hs).map
  have hdvd₀ : P i * P j ∣ ∏ k, P k := by
    rw [← Finset.prod_pair hne]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
  have hij' : P i = P j := hij
  have hdvd : P i * P i ∣ ∏ k, P k := by
    rw [← hij'] at hdvd₀
    exact hdvd₀
  have hu : IsUnit (P i) := hS.squarefree (P i) hdvd
  have h0 : (P i).natDegree = 0 := natDegree_eq_zero_of_isUnit hu
  rw [hPdef] at h0
  simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h0
  omega

/-- A matrix with irreducible characteristic polynomial has positive size. -/
theorem pos_of_irreducible_charpoly {K : Type*} [Field K] {n : ℕ} {g : GeneralLinear n K}
    (hg : Irreducible (g : Matrix (Fin n) (Fin n) K).charpoly) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exfalso
    have h1 : (g : Matrix (Fin n) (Fin n) K).charpoly = 1 :=
      (Monic.natDegree_eq_zero (Matrix.charpoly_monic _)).mp
        (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hn])
    exact hg.not_isUnit (h1 ▸ isUnit_one)
  · exact hn

open Classical in
/-- Counting the classes of `GL_m(E)` in a regular elliptic class of `GL_{md}(F)`.

Let `r j`, `j < n`, be pairwise non-conjugate elements of `GL_m(E)`, and `Q ∈ GL_{md}(F)`
regular elliptic. Suppose every `s ∈ GL_m(E)` with `ι s` conjugate to `Q` is conjugate to some
`r j`, and some `s₀` with `ι s₀` conjugate to `Q` exists. Then exactly `d` of the `r j` have
`ι (r j)` conjugate to `Q`: the classes of the Galois conjugates `σ^i(s₀)`, `i < d`. -/
theorem card_filter_restrictionEmbedding_conj (h : IsCyclicAlgebra σ d)
    (b : Module.Basis (Fin d) F E) {n : ℕ} (r : Fin n → GeneralLinear m E)
    (hD : ∀ (j j' : Fin n) (z : GeneralLinear m E), z⁻¹ * r j * z = r j' → j = j')
    {Q : GeneralLinear (m * d) F} (hQ : IsRegularElliptic Q)
    (hC : ∀ (s : GeneralLinear m E) (y : GeneralLinear (m * d) F),
      restrictionEmbedding b m s * y = y * Q →
        ∃ (j : Fin n) (z : GeneralLinear m E), z⁻¹ * r j * z = s)
    {s₀ : GeneralLinear m E} {y₀ : GeneralLinear (m * d) F}
    (h₀ : restrictionEmbedding b m s₀ * y₀ = y₀ * Q) :
    (Finset.univ.filter fun j => ∃ y : GeneralLinear (m * d) F,
      restrictionEmbedding b m (r j) * y = y * Q).card = d := by
  classical
  set ι := restrictionEmbedding b m with hιdef
  have hι₀ : ι s₀ = (y₀⁻¹)⁻¹ * Q * y₀⁻¹ := by
    rw [inv_inv, ← h₀, mul_inv_cancel_right]
  have hchar₀ : (ι s₀ : Matrix (Fin (m * d)) (Fin (m * d)) F).charpoly =
      (Q : Matrix (Fin (m * d)) (Fin (m * d)) F).charpoly := by
    rw [hι₀, charpoly_glConj]
  have hreg₀ : IsRegularSemisimple (ι s₀) := by
    change (ι s₀ : Matrix (Fin (m * d)) (Fin (m * d)) F).charpoly.Separable
    rw [hchar₀]
    exact hQ.1
  have hirr₀ : Irreducible (s₀ : Matrix (Fin m) (Fin m) E).charpoly :=
    irreducible_charpoly_of_restrictionEmbedding h b (by rw [hchar₀]; exact hQ.2)
  have hm : 0 < m := pos_of_irreducible_charpoly hirr₀
  -- the Galois conjugates of `s₀` and their classes among the `r j`
  let s : Fin d → GeneralLinear m E := fun i => entrywiseAut (σ ^ (i : ℕ)) m s₀
  let g : Fin d → GeneralLinear (m * d) F := fun i => restrictionGaloisUnit b (σ ^ (i : ℕ)) m * y₀
  have hs (i : Fin d) : ι (s i) * g i = g i * Q := by
    change restrictionEmbedding b m (entrywiseAut (σ ^ (i : ℕ)) m s₀) *
      (restrictionGaloisUnit b (σ ^ (i : ℕ)) m * y₀) = _
    rw [restrictionEmbedding_entrywiseAut, mul_assoc, mul_assoc, inv_mul_cancel_left,
      ← hιdef, mul_assoc, h₀]
  choose jf zf hjz using fun i => hC (s i) (g i) (hs i)
  have hmem (i : Fin d) : ∃ y : GeneralLinear (m * d) F, ι (r (jf i)) * y = y * Q := by
    refine ⟨ι (zf i) * g i, ?_⟩
    have hr : r (jf i) = zf i * s i * (zf i)⁻¹ := by
      rw [← hjz i]
      group
    rw [hr, map_mul, map_mul, map_inv]
    calc ι (zf i) * ι (s i) * (ι (zf i))⁻¹ * (ι (zf i) * g i) = ι (zf i) * (ι (s i) * g i) := by
          group
      _ = ι (zf i) * (g i * Q) := by rw [hs i]
      _ = ι (zf i) * g i * Q := by group
  have hinj : Function.Injective jf := by
    intro i i' hii
    apply eq_of_charpoly_entrywiseAut_pow_eq h b hm hreg₀
    change (s i : Matrix (Fin m) (Fin m) E).charpoly = (s i' : Matrix (Fin m) (Fin m) E).charpoly
    rw [← hjz i, ← hjz i', charpoly_glConj, charpoly_glConj, hii]
  have hEq : (Finset.univ.filter fun j => ∃ y : GeneralLinear (m * d) F,
      ι (r j) * y = y * Q) = Finset.univ.image jf := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨y, hy⟩
      have hx : ι (r j) = (y₀ * y⁻¹)⁻¹ * ι s₀ * (y₀ * y⁻¹) := by
        rw [hι₀]
        calc ι (r j) = y * Q * y⁻¹ := by rw [← hy, mul_inv_cancel_right]
          _ = _ := by group
      obtain ⟨e, k, hk⟩ := exists_conj_entrywiseAut_of_restriction_conj h b hm hirr₀ hreg₀ hx
      refine ⟨e, hD (jf e) j (zf e * k) ?_⟩
      rw [hk]
      change _ = k⁻¹ * s e * k
      rw [← hjz e]
      group
    · rintro ⟨i, rfl⟩
      exact hmem i
  rw [hEq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

end Langlands.BaseChange
