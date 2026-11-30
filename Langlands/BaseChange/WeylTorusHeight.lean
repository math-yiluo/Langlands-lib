import Langlands.BaseChange.GeneralLinearSchwartzWeights
import Langlands.BaseChange.WeylIntegrationData
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.OppositeUnipotentDisplacement
import Langlands.LinearAlgebra.MatrixSquarefreeCharpolyConjugacy
import Langlands.LocalField.FiniteExtension
import Langlands.Representation.Plancherel.RationalCompactLatticePolynomialBoundProof
import Mathlib.FieldTheory.SplittingField.Construction

/-! # Height of maximal torus points in their matrix conjugacy classes -/

noncomputable section

namespace Langlands.BaseChange.WeylTorus

open HarishChandraSchwartz JacquetLanglands Matrix _root_.Polynomial

universe u

private theorem exists_diagonal_conj {E : Type u} [Field E] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) E) (hA : A.charpoly.Separable) (hsplit : A.charpoly.Splits) :
    ∃ (q : GeneralLinear n E) (d : Fin n → E), Function.Injective d ∧
      q.val * A * q⁻¹.val = diagonal d := by
  classical
  let roots : Finset E := ⟨A.charpoly.roots, nodup_roots hA⟩
  have hcard : roots.card = n := by
    change A.charpoly.roots.card = n
    rw [← hsplit.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let e := (Finset.equivFinOfCardEq hcard).symm
  let d : Fin n → E := fun i => (e i).val
  have hd : Function.Injective d := Subtype.val_injective.comp e.injective
  have hchar : A.charpoly = (diagonal d).charpoly := by
    rw [charpoly_diagonal]
    calc
      A.charpoly = (A.charpoly.roots.map fun x => X - C x).prod :=
        (prod_multiset_X_sub_C_of_monic_of_roots_card_eq
          A.charpoly_monic hsplit.natDegree_eq_card_roots.symm).symm
      _ = ∏ x ∈ roots, (X - C x) := rfl
      _ = ∏ i, (X - C (d i)) := by
        rw [← Finset.prod_coe_sort]
        exact (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
  obtain ⟨q, hq⟩ := matrixConj_of_squarefree_charpoly_eq A (diagonal d) hA.squarefree hchar
  exact ⟨q, d, hd, hq⟩

private theorem eq_diagonal_of_commute {E : Type u} [Field E] {n : ℕ}
    {d : Fin n → E} (hd : Function.Injective d) {A : Matrix (Fin n) (Fin n) E}
    (h : Commute A (diagonal d)) : A = diagonal A.diag := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  · rw [diagonal_apply_ne _ hij]
    have he := congrArg (fun M : Matrix (Fin n) (Fin n) E => M i j) h.eq
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (d i)] at he
    have hz : A i j * (d j - d i) = 0 := by rw [mul_sub, he, sub_self]
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (hd.ne (Ne.symm hij)))

private theorem entryNorm_diagonal_le_of_conj {E : Type u} [NormedField E]
    [IsUltrametricDist E] {n : ℕ} [Nonempty (Fin n)] {A : Matrix (Fin n) (Fin n) E}
    (q : GeneralLinear n E) {d : Fin n → E} (h : q.val * A * q⁻¹.val = diagonal d) :
    HarishChandraSchwartz.entryNorm (diagonal d) ≤ HarishChandraSchwartz.entryNorm A := by
  have hIntertwine : A * q⁻¹.val = q⁻¹.val * diagonal d := by
    rw [← h]
    simp only [← mul_assoc, Units.inv_mul, one_mul]
  have hEigen (i : Fin n) : ‖d i‖ ≤ HarishChandraSchwartz.entryNorm A := by
    let v : Fin n → E := fun j => q⁻¹.val j i
    have hv : v ≠ 0 := by
      intro hz
      have hc (j : Fin n) : q⁻¹.val j i = 0 := congrFun hz j
      have hI := congrArg (fun M : Matrix (Fin n) (Fin n) E => M i i) q.val_inv
      change (q.val * q⁻¹.val) i i = (1 : Matrix (Fin n) (Fin n) E) i i at hI
      simp only [Matrix.mul_apply, hc, mul_zero, Finset.sum_const_zero, Matrix.one_apply_eq,
        zero_ne_one] at hI
    have he : A *ᵥ v = d i • v := by
      funext j
      have hji := congrArg (fun M : Matrix (Fin n) (Fin n) E => M j i) hIntertwine
      rw [Matrix.mul_diagonal, mul_comm] at hji
      exact hji
    have hb := norm_mulVec_le A v
    rw [he, norm_smul] at hb
    exact le_of_mul_le_mul_right hb (norm_pos_iff.mpr hv)
  refine HarishChandraSchwartz.entryNorm_le fun i j => ?_
  by_cases hij : i = j
  · subst j
    simpa using hEigen i
  · simpa only [diagonal_apply_ne _ hij, norm_zero] using
      HarishChandraSchwartz.entryNorm_nonneg A

private theorem entryNorm_le_conj_of_diagonalization {E : Type u} [NormedField E]
    [IsUltrametricDist E] {n : ℕ} [Nonempty (Fin n)] (A : Matrix (Fin n) (Fin n) E)
    (q x : GeneralLinear n E) {d : Fin n → E} (h : q.val * A * q⁻¹.val = diagonal d) :
    HarishChandraSchwartz.entryNorm A ≤ glNorm q ^ 2 *
      HarishChandraSchwartz.entryNorm (x⁻¹.val * A * x.val) := by
  let B := x⁻¹.val * A * x.val
  have hB : (q * x).val * B * (q * x)⁻¹.val = diagonal d := by
    rw [← h]
    simp only [B, _root_.mul_inv_rev, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left]
  have hA : A = q⁻¹.val * diagonal d * q.val := by
    rw [← h]
    simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  calc
    _ ≤ glNorm q ^ 2 * HarishChandraSchwartz.entryNorm (diagonal d) := by
      conv_lhs => rw [hA]
      refine (HarishChandraSchwartz.entryNorm_mul_le _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right (HarishChandraSchwartz.entryNorm_mul_le _ _)
        (HarishChandraSchwartz.entryNorm_nonneg _)).trans ?_
      have hle := mul_le_mul (mul_le_mul_of_nonneg_right
        (le_max_right (HarishChandraSchwartz.entryNorm q.val)
          (HarishChandraSchwartz.entryNorm q⁻¹.val))
        (HarishChandraSchwartz.entryNorm_nonneg (diagonal d)))
        (le_max_left (HarishChandraSchwartz.entryNorm q.val)
          (HarishChandraSchwartz.entryNorm q⁻¹.val))
        (HarishChandraSchwartz.entryNorm_nonneg q.val)
        (mul_nonneg (glNorm_nonneg q) (HarishChandraSchwartz.entryNorm_nonneg (diagonal d)))
      calc
        _ ≤ glNorm q * HarishChandraSchwartz.entryNorm (diagonal d) * glNorm q := hle
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (entryNorm_diagonal_le_of_conj (q * x) hB) (sq_nonneg _)

private theorem residueEntryNorm_le_of_bound_after_map
    {F E : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [NormedField E] {n : ℕ} [Nonempty (Fin n)]
    (ι : F →+* E)
    (hι : ∀ x y : F, ‖ι x‖ ≤ ‖ι y‖ →
      LocalField.residueNormalizedAbsoluteValue F x ≤ LocalField.residueNormalizedAbsoluteValue F y)
    (A B : Matrix (Fin n) (Fin n) F) (a : F)
    (h : HarishChandraSchwartz.entryNorm (A.map ι) ≤
      ‖ι a‖ * HarishChandraSchwartz.entryNorm (B.map ι)) :
    BaseChange.entryNorm F n A ≤
      LocalField.residueNormalizedAbsoluteValue F a * BaseChange.entryNorm F n B := by
  let absF := LocalField.residueNormalizedAbsoluteValue F
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun ij : Fin n × Fin n => ‖(B.map ι) ij.1 ij.2‖)
  have hp' : HarishChandraSchwartz.entryNorm (B.map ι) = ‖ι (B p.1 p.2)‖ := hp
  refine BaseChange.entryNorm_le
    (mul_nonneg (AbsoluteValue.nonneg absF a) (BaseChange.entryNorm_nonneg B)) fun i j => ?_
  have hb : ‖ι (A i j)‖ ≤ ‖ι a‖ * HarishChandraSchwartz.entryNorm (B.map ι) :=
    (norm_le_entryNorm (A.map ι) i j).trans h
  rw [hp', ← norm_mul, ← map_mul] at hb
  calc
    absF (A i j) ≤ absF (a * B p.1 p.2) := hι _ _ hb
    _ = absF a * absF (B p.1 p.2) := AbsoluteValue.map_mul absF _ _
    _ ≤ absF a * BaseChange.entryNorm F n B :=
      mul_le_mul_of_nonneg_left (BaseChange.le_entryNorm B p.1 p.2) (AbsoluteValue.nonneg absF a)

private theorem matrixHeight_le_add_of_entryNorm_le
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (hn : 0 < n)
    (T : WeylTorus F n) {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ (t : T.val) (x : GeneralLinear n F), BaseChange.entryNorm F n t.val.val ≤
      B * BaseChange.entryNorm F n (x⁻¹ * t.val * x).val)
    (t : T.val) (x : GeneralLinear n F) :
    matrixHeight F n t.val ≤ Real.log B + matrixHeight F n (x⁻¹ * t.val * x) := by
  let y := x⁻¹ * t.val * x
  have hI : x⁻¹ * (t⁻¹).val * x = y⁻¹ := by
    change x⁻¹ * t.val⁻¹ * x = y⁻¹
    simp only [y, _root_.mul_inv_rev, inv_inv, mul_assoc]
  have h1 := h t x
  have h2 := h t⁻¹ x
  rw [hI] at h2
  change Real.log (max (BaseChange.entryNorm F n t.val.val)
    (BaseChange.entryNorm F n t.val⁻¹.val)) ≤
      Real.log B +
        Real.log (max (BaseChange.entryNorm F n y.val) (BaseChange.entryNorm F n y⁻¹.val))
  rw [← Real.log_mul (zero_lt_one.trans_le hB).ne'
    (zero_lt_one.trans_le (one_le_max_entryNorm hn y)).ne']
  have hpos := zero_lt_one.trans_le (one_le_max_entryNorm hn t.val)
  have hB0 := zero_le_one.trans hB
  refine Real.log_le_log hpos (max_le ?_ ?_)
  · exact h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hB0)
  · exact h2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hB0)

/-- The matrix height of points of a fixed rational maximal torus is bounded by the
height of any conjugate plus a constant depending only on the torus. -/
def WeylTorusHeightStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (T : WeylTorus F n),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : T.val) (x : GeneralLinear n F),
      matrixHeight F n (t : GeneralLinear n F) ≤
        C + matrixHeight F n (x⁻¹ * (t : GeneralLinear n F) * x)

private theorem heightStatement_of_simultaneous_diagonalization
    {F E : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [NormedField E] [IsUltrametricDist E]
    {n : ℕ} (hn : 0 < n) (T : WeylTorus F n) (ι : F →+* E)
    (hι : ∀ x y : F, ‖ι x‖ ≤ ‖ι y‖ →
      LocalField.residueNormalizedAbsoluteValue F x ≤ LocalField.residueNormalizedAbsoluteValue F y)
    (hlarge : ∀ M : ℝ, ∃ a : F, M < ‖ι a‖)
    (q : GeneralLinear n E)
    (hdiag : ∀ t : T.val, ∃ d : Fin n → E,
      q.val * (Matrix.GeneralLinearGroup.map ι t.val).val * q⁻¹.val = diagonal d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : T.val) (x : GeneralLinear n F),
      matrixHeight F n t.val ≤ C + matrixHeight F n (x⁻¹ * t.val * x) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let φ : GeneralLinear n F →* GeneralLinear n E := Matrix.GeneralLinearGroup.map ι
  let absF := LocalField.residueNormalizedAbsoluteValue F
  have hφmap (g : GeneralLinear n F) : (φ g).val = g.val.map ι := by
    ext i j
    exact Matrix.GeneralLinearGroup.map_apply ι i j g
  obtain ⟨a, ha⟩ := hlarge (max 1 (glNorm q ^ 2))
  have ha1 : 1 ≤ absF a := by
    rw [← AbsoluteValue.map_one absF]
    apply hι 1 a
    simpa only [map_one, norm_one] using (le_max_left 1 (glNorm q ^ 2)).trans ha.le
  have hentry (t : T.val) (x : GeneralLinear n F) :
      BaseChange.entryNorm F n t.val.val ≤
        absF a * BaseChange.entryNorm F n (x⁻¹ * t.val * x).val := by
    obtain ⟨b, hb⟩ := hdiag t
    let y := x⁻¹ * t.val * x
    have hφy : (φ y).val = (φ x)⁻¹.val * (φ t).val * (φ x).val := by
      simp only [y, map_mul, map_inv, Units.val_mul]
    have hNorm : HarishChandraSchwartz.entryNorm (φ t).val ≤
        ‖ι a‖ * HarishChandraSchwartz.entryNorm (φ y).val := by
      rw [hφy]
      exact (entryNorm_le_conj_of_diagonalization (φ t).val q (φ x) hb).trans
        (mul_le_mul_of_nonneg_right ((le_max_right 1 (glNorm q ^ 2)).trans ha.le)
          (HarishChandraSchwartz.entryNorm_nonneg _))
    rw [hφmap, hφmap] at hNorm
    exact residueEntryNorm_le_of_bound_after_map ι hι t.val.val y.val a hNorm
  exact ⟨Real.log (absF a), Real.log_nonneg ha1,
    matrixHeight_le_add_of_entryNorm_le hn T ha1 hentry⟩

/-- Over a fixed splitting field, a diagonalizing frame bounds the height on the torus
by the eigenvalue norms. Each eigenvalue norm is bounded by the norm of any conjugate. -/
theorem exists_matrixHeight_le_conjugates : WeylTorusHeightStatement.{u} := by
  classical
  intro F _ _ _ _ n T
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, le_rfl, by simp [matrixHeight_zero_dim]⟩
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  obtain ⟨γ, hγ, hT⟩ := T.property
  let E := γ.val.charpoly.SplittingField
  let : NontriviallyNormedField E := LocalField.FiniteExtension.normedField F E
  let : NormedAlgebra F E := LocalField.FiniteExtension.normedAlgebra F E
  let : IsUltrametricDist E := LocalField.FiniteExtension.ultrametric F E
  let ι := algebraMap F E
  let φ : GeneralLinear n F →* GeneralLinear n E := Matrix.GeneralLinearGroup.map ι
  have hγsep : (φ γ).val.charpoly.Separable := by
    change (γ.val.map ι).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact hγ.map
  have hγsplit : (φ γ).val.charpoly.Splits := by
    change (γ.val.map ι).charpoly.Splits
    rw [Matrix.charpoly_map]
    exact SplittingField.splits _
  obtain ⟨q, d, hd, hq⟩ := exists_diagonal_conj (φ γ).val hγsep hγsplit
  have hdiag (t : T.val) : ∃ a : Fin n → E,
      q.val * (φ t).val * q⁻¹.val = diagonal a := by
    have ht : Commute (t : GeneralLinear n F) γ := by
      have ht : t.val ∈ glCentralizer γ :=
        (congrArg (fun H : Subgroup (GeneralLinear n F) => t.val ∈ H) hT).mpr t.property
      rwa [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at ht
    let A := q.val * (φ t).val * q⁻¹.val
    refine ⟨A.diag, eq_diagonal_of_commute hd ?_⟩
    rw [← hq]
    have h : (φ t).val * (φ γ).val = (φ γ).val * (φ t).val :=
      ((ht.map φ).map (Units.coeHom _)).eq
    change A * (q.val * (φ γ).val * q⁻¹.val) = (q.val * (φ γ).val * q⁻¹.val) * A
    simpa only [A, mul_assoc, Units.inv_mul_cancel_left] using
      congrArg (fun p : Matrix (Fin n) (Fin n) E => q.val * p * q⁻¹.val) h
  refine heightStatement_of_simultaneous_diagonalization hn T ι ?_ ?_ q hdiag
  · intro b c h
    refine LocalField.residueNormalizedAbsoluteValue_le_of_vle F
      ((Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation F) b c).mpr
        ((LocalGalois.localNormedField_le F b c).mp ?_))
    simpa only [ι, norm_algebraMap'] using h
  · intro M
    obtain ⟨a, ha⟩ := NormedField.exists_lt_norm F M
    exact ⟨a, by simpa only [ι, norm_algebraMap'] using ha⟩

end Langlands.BaseChange.WeylTorus
