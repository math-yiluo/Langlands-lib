import Langlands.Covering.KazhdanPatterson.KPStarSpectralSign
import Langlands.BaseChange.AuxiliaryTransferInvariance
import Langlands.BaseChange.WeylTorusConjugatorHeight
import Langlands.BaseChange.RegularLeviNormRepresentative

/-! # The quadratic star sign of a block diagonal element -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.Polynomial LocalClassField JacquetLanglands
open GeneralLinear (determinant BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open Classical

namespace BlockStar

variable {F E : Type} [Field F] [Field E] [Algebra F E] {r n : ℕ}

private theorem exists_diagonalUnits_with_nonzero_sums [IsAlgClosed E] (g : GeneralLinear r F)
    (he : Even n) (hreg : JacquetLanglands.IsRegularSemisimple (g ^ n)) :
    ∃ (h : GeneralLinear r E) (d : Fin r → Eˣ),
      h⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F E) g * h = diagonalUnits d ∧
      ∀ i j, i ≠ j → (d i : E) + (d j : E) ≠ 0 := by
  classical
  let φ : GeneralLinear r F →* GeneralLinear r E :=
    Matrix.GeneralLinearGroup.map (algebraMap F E)
  let A := (φ (g ^ n)).val
  have hsep : A.charpoly.Separable := by
    change ((g ^ n).val.map (algebraMap F E)).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact hreg.map
  obtain ⟨w, d, hd, hw⟩ :=
    BaseChange.WeylTorus.exists_mul_eq_diagonal_mul A hsep (IsAlgClosed.splits _)
  let b := w * φ g * w⁻¹
  have hbpow : (b ^ n).val = Matrix.diagonal d := by
    rw [show b ^ n = w * φ (g ^ n) * w⁻¹ by
      rw [map_pow φ]
      exact conj_pow (a := w) (b := φ g) (i := n)]
    change w.val * A * w⁻¹.val = Matrix.diagonal d
    rw [hw, mul_assoc, Units.mul_inv, mul_one]
  have hcomm : b.val * Matrix.diagonal d = Matrix.diagonal d * b.val := by
    rw [← hbpow]
    exact congrArg Units.val ((Commute.refl b).pow_right n).eq
  have hdiag : b.val = Matrix.diagonal b.val.diag :=
    BaseChange.WeylTorus.eq_diagonal_of_commute_diagonal hd hcomm
  obtain ⟨a, ha⟩ := Matrix.isUnit_diagonal.mp (hdiag ▸ b.isUnit)
  let u (i : Fin r) := Units.map (Pi.evalMonoidHom (fun _ : Fin r => E) i) a
  have hbu : b.val = Matrix.diagonal (fun i => (u i : E)) :=
    hdiag.trans (congrArg Matrix.diagonal ha.symm)
  have hu (i : Fin r) : (u i : E) ^ n = d i := by
    rw [Units.val_pow_eq_pow_val, hbu, Matrix.diagonal_pow] at hbpow
    simpa only [Matrix.diagonal_apply_eq, Pi.pow_apply] using congrArg (fun M => M i i) hbpow
  refine ⟨w⁻¹, u, Units.ext (by simpa only [inv_inv, diagonalUnits_val] using hbu), ?_⟩
  intro i j hij hsum
  apply hij (hd ?_)
  rw [← hu i, ← hu j, eq_neg_of_add_eq_zero_left hsum, he.neg_pow]

omit [Algebra F E] in
private theorem map_kpRootSumDiscriminant (φ : F →+* E)
    (g : Matrix (Fin r) (Fin r) F) :
    φ (kpRootSumDiscriminant g) = kpRootSumDiscriminant (g.map φ) := by
  rw [kpRootSumDiscriminant, kpRootSumDiscriminant, RingHom.map_det]
  congr 1
  ext p q
  change φ (kpSkewDerivationMatrix g p q) = _
  simp only [kpSkewDerivationMatrix, Matrix.map_apply]
  split_ifs <;> simp

variable [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem spectral_matrix (g : GeneralLinear r F) (he : Even n) (hreg : IsRegularSemisimple (g ^ n)) :
    Good g.val.charpoly ∧ Spectral g.val.charpoly (determinant g) (kpStarSign g) := by
  let E := AlgebraicClosure F
  let χ := g.val.charpoly
  let R := kpRootSumDiscriminant g.val
  let φ : GeneralLinear r F →* GeneralLinear r E :=
    Matrix.GeneralLinearGroup.map (algebraMap F E)
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let : NeZero (2 : E) := ⟨two_ne_zero⟩
  obtain ⟨h, d, hd, hsum⟩ := exists_diagonalUnits_with_nonzero_sums (E := E) g he hreg
  have hχ : χ.map (algebraMap F E) = ∏ j, (X - C (d j : E)) := by
    dsimp only [χ]
    rw [← Matrix.charpoly_map]
    change (φ g).val.charpoly = _
    rw [← BaseChange.charpoly_conj h, hd, diagonalUnits_val, Matrix.charpoly_diagonal]
  have hRoots : χ.aroots E = Finset.univ.val.map (fun j => (d j : E)) := by
    change (χ.map (algebraMap F E)).roots = _
    rw [hχ, Finset.prod_eq_multiset_prod]
    change ((Finset.univ.val.map ((fun x : E => X - C x) ∘ fun j => (d j : E))).prod).roots = _
    rw [← Multiset.map_map, roots_multiset_prod_X_sub_C]
  have hRprod : algebraMap F E R = ∏ p : KPIndexPair r, ((d p.1.1 : E) + d p.1.2) := by
    dsimp only [R]
    rw [map_kpRootSumDiscriminant]
    change kpRootSumDiscriminant (φ g).val = _
    rw [← kpRootSumDiscriminant_conj h, hd, diagonalUnits_val, kpRootSumDiscriminant_diagonal]
  have hR : R ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hRprod
    exact (Finset.prod_ne_zero_iff.mpr (fun p _ => hsum _ _ (ne_of_lt p.2))) hRprod.symm
  have hDet : algebraMap F E (determinant g : F) = ∏ j, (d j : E) := by
    change algebraMap F E g.val.det = _
    rw [RingHom.map_det]
    change (φ g).val.det = _
    rw [← Matrix.det_units_conj' h]
    change (h⁻¹ * φ g * h).val.det = _
    rw [hd, diagonalUnits_val, Matrix.det_diagonal]
  have hm := Matrix.charpoly_monic g.val
  refine ⟨⟨hm, ?_⟩, hm, ?_, R, hR, ?_, ?_⟩
  · intro x hx
    rw [hRoots] at hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
    refine ⟨(d i).ne_zero, ?_⟩
    rw [shift_roots hm, hRoots]
    apply map_nz
    intro y hy
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hy
    by_cases hij : i = j
    · rw [hij, ← two_mul]
      exact mul_ne_zero two_ne_zero (d j).ne_zero
    exact hsum i j hij
  · apply (algebraMap F E).injective
    rw [map_detRoots hm, hRoots, hDet, Finset.prod_eq_multiset_prod]
  · rw [hRprod, hRoots, pairs_fin]
  · rw [kpStarSign, factors, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    rw [dite_eq_left hR]
    exact congrArg (_ * ·) (symbol_units (-1 : Fˣ) (Units.mk0 R hR)).symm

end BlockStar

open BlockStar

/-- The extra sign on joining the blocks is the product of the quadratic
Hilbert symbols of the block determinants over increasing pairs. -/
theorem kpStarSign_leviEmbedding {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {r n : ℕ} (B : BlockShape r)
    (z : B.Levi F) (he : Even n) (hreg : IsRegularSemisimple ((B.leviEmbedding F z) ^ n)) :
    kpStarSign (B.leviEmbedding F z) = (∏ i, kpStarSign (z i)) *
      ∏ p : KPIndexPair B.length, hilbertSymbol F (determinant (z p.1.1)) (determinant (z p.1.2)) := by
  obtain ⟨hg, hs⟩ := spectral_matrix _ he hreg
  rw [BaseChange.charpoly_leviEmbedding] at hg hs
  have hr (i : Fin B.length) : IsRegularSemisimple (z i ^ n) := by
    rw [← map_pow, IsRegularSemisimple, BaseChange.charpoly_leviEmbedding] at hreg
    exact hreg.of_dvd (Finset.dvd_prod_of_mem (fun j => ((z ^ n) j).val.charpoly)
      (Finset.mem_univ i))
  have h := spectral_prod Finset.univ _ _ _ (fun i => (spectral_matrix _ he (hr i)).2) hg
  rw [pairs_fin] at h
  exact hs.unique h

end Langlands.KazhdanPatterson
