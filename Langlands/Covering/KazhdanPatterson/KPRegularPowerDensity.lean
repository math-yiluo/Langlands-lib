import Langlands.BaseChange.TwistedCharacter.RegularLine
import Langlands.Covering.KazhdanPatterson.MetaplecticStarMap
import Langlands.BaseChange.CyclicInductionRegularDensity

/-! # Density of regular powers away from the zero set of the root-sum discriminant -/

noncomputable section

namespace Langlands.KazhdanPatterson.EllipticStar

open BaseChange JacquetLanglands Filter _root_.Polynomial
open scoped _root_.Topology

private def matrixResultant {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : R :=
  M.charpoly.resultant M.charpoly.derivative n (n - 1)

private theorem matrixResultant_map {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    matrixResultant (M.map φ) = φ (matrixResultant M) := by
  unfold matrixResultant
  rw [Matrix.charpoly_map, derivative_map, resultant_map_map]

variable {F : Type*} [Field F] {n r : ℕ}

private theorem matrixResultant_ne_zero (M : Matrix (Fin n) (Fin n) F) :
    matrixResultant M ≠ 0 ↔ M.charpoly.Separable := by
  let p := M.charpoly
  have hmonic : p.Monic := Matrix.charpoly_monic _
  have hdeg : p.natDegree = n := by simp [p, Matrix.charpoly_natDegree_eq_dim]
  change p.resultant p.derivative n (n - 1) ≠ 0 ↔ p.Separable
  have hder : p.derivative.natDegree ≤ n - 1 := hdeg ▸ natDegree_derivative_le p
  have hresult : p.resultant p.derivative n (n - 1) = p.resultant p.derivative := calc
    _ = p.resultant p.derivative n (p.derivative.natDegree +
        (n - 1 - p.derivative.natDegree)) := by rw [Nat.add_sub_of_le hder]
    _ = _ := by
      rw [resultant_add_right_deg _ _ _ _ _ le_rfl, ← hdeg, coeff_natDegree,
        hmonic.leadingCoeff, one_pow, one_mul]
  rw [hresult, ← isUnit_iff_ne_zero, isUnit_resultant_iff_isCoprime hmonic, separable_def]

private def skew {R : Type*} [CommRing R] (g : Matrix (Fin r) (Fin r) R) :
    Matrix (KPIndexPair r) (KPIndexPair r) R :=
  fun p q =>
    (if q.1.2 = p.1.2 then g p.1.1 q.1.1 else 0) - (if q.1.1 = p.1.2 then g p.1.1 q.1.2 else 0) +
      ((if p.1.1 = q.1.1 then g p.1.2 q.1.2 else 0) - (if p.1.1 = q.1.2 then g p.1.2 q.1.1 else 0))

variable [CharZero F]

private theorem good_diagonal (r : ℕ) (hn : n ≠ 0) :
    ∃ B : Matrix (Fin r) (Fin r) F,
      matrixResultant (B ^ n) * kpRootSumDiscriminant B ≠ 0 := by
  let a (i : Fin r) : F := ((i.val + 1 : ℕ) : F)
  refine ⟨Matrix.diagonal a, mul_ne_zero (matrixResultant_ne_zero _ |>.mpr ?_) ?_⟩
  · rw [Matrix.diagonal_pow, Matrix.charpoly_diagonal]
    apply separable_prod_X_sub_C_iff.2
    intro i j h
    change a i ^ n = a j ^ n at h
    apply Fin.ext
    have hnat : (i.val + 1) ^ n = (j.val + 1) ^ n := Nat.cast_injective (R := F)
      (by simpa only [Nat.cast_pow, a] using h)
    have hpow : StrictMono (fun a : ℕ => a ^ n) := fun _ _ hlt => Nat.pow_lt_pow_left hlt hn
    exact Nat.succ_injective (hpow.injective hnat)
  · rw [kpRootSumDiscriminant_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro p _
    unfold a
    rw [← Nat.cast_add, Nat.cast_ne_zero]
    omega

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- In every neighborhood there is an element with regular semisimple power and
nonzero root-sum discriminant. -/
theorem exists_regular_power (hn : n ≠ 0) (g : GeneralLinear r F)
    {N : Set (GeneralLinear r F)} (hN : N ∈ 𝓝 g) :
    ∃ x ∈ N, IsRegularSemisimple (x ^ n) ∧ kpRootSumDiscriminant x.val ≠ 0 := by
  have := LocalFieldTopology.t2Space F
  obtain ⟨B, hB⟩ := good_diagonal (F := F) r hn
  let D := matrixLinePolynomial g.val B
  let L : F → Matrix (Fin r) (Fin r) F := fun t => g.val + t • (B - g.val)
  let p := matrixResultant (D ^ n) * (skew D).det
  have he (t : F) : p.eval t = matrixResultant (L t ^ n) * kpRootSumDiscriminant (L t) := by
    change evalRingHom t (matrixResultant (D ^ n) * (skew D).det) = _
    have hd : (evalRingHom t).mapMatrix D = L t := matrixLinePolynomial_eval _ _ _
    rw [map_mul, ← matrixResultant_map, ← RingHom.mapMatrix_apply, map_pow, hd,
      RingHom.map_det, kpRootSumDiscriminant]
    congr 2
    rw [← hd, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
    ext i j
    simp only [Matrix.map_apply, skew, kpSkewDerivationMatrix]
    split_ifs <;> simp
  have hp : p ≠ 0 := by
    intro h
    apply hB
    simpa [L, h, add_comm] using (he 1).symm
  obtain ⟨A, hA, hAN⟩ : ∃ A ∈ 𝓝 g.val, Units.val ⁻¹' A ⊆ N := by
    rw [(isEmbedding_generalLinear_val r).isInducing.nhds_eq_comap] at hN
    exact Filter.mem_comap.1 hN
  have hc : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : L 0 = g.val := by simp [L]
  have hu : ∀ᶠ t in 𝓝 (0 : F), (L t).det ≠ 0 := by
    apply hc.matrix_det.continuousAt.eventually_ne
    rw [h0]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  have ha : ∀ᶠ t in 𝓝 (0 : F), L t ∈ A := hc.continuousAt.preimage_mem_nhds (h0 ▸ hA)
  have := LocalField.nhdsNE_zero_neBot F
  obtain ⟨t, ⟨ht, ht'⟩, hpt⟩ := (((ha.and hu).filter_mono (nhdsWithin_le_nhds
    (s := {(0 : F)}ᶜ))).and ((eventually_eval_ne_zero_cofinite hp).filter_mono
      (nhdsNE_le_cofinite 0))).exists
  rw [he, mul_ne_zero_iff, matrixResultant_ne_zero] at hpt
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (L t) ht', hAN ht, hpt⟩

end Langlands.KazhdanPatterson.EllipticStar
