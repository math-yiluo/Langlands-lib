import Langlands.BaseChange.GeneralLinearProjectedAdjointDiscriminantBound
import Langlands.BaseChange.OrdinaryWeylDiscriminantWindowLIntegral
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Height
import Langlands.LinearAlgebra.MatrixSquarefreeCharpolyConjugacy
import Langlands.LocalField.FiniteExtension
import Langlands.Representation.Plancherel.RationalCompactLatticePolynomialBoundProof
import Mathlib.FieldTheory.SplittingField.Construction

/-! # Projected adjoint minors on compact sets of torus points -/

noncomputable section

namespace Langlands.BaseChange

open JacquetLanglands Matrix _root_.Polynomial HarishChandraSchwartz
open Langlands.GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)

universe u

private theorem exists_split_frame {F : Type u} [Field F] {n : ℕ} (T : WeylTorus F n)
    {γ : GeneralLinear n F} (hγ : IsRegularSemisimple γ) (hT : glCentralizer γ = T.val) :
    let E := γ.val.charpoly.SplittingField
    ∃ q : GeneralLinear n E, ∀ t : T.val, ∃ a : Fin n → Eˣ,
      q⁻¹ * baseChange F E n t.val * q = diagonalUnits a := by
  classical
  let E := γ.val.charpoly.SplittingField
  let φ := baseChange F E n
  let A := (φ γ).val
  have hsep : A.charpoly.Separable := by
    change (γ.val.map (algebraMap F E)).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact hγ.map
  have hsplit : A.charpoly.Splits := by
    change (γ.val.map (algebraMap F E)).charpoly.Splits
    rw [Matrix.charpoly_map]
    exact SplittingField.splits _
  let roots : Finset E := ⟨A.charpoly.roots, nodup_roots hsep⟩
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
  obtain ⟨q, hq⟩ := matrixConj_of_squarefree_charpoly_eq A (diagonal d) hsep.squarefree hchar
  refine ⟨q⁻¹, fun t => ?_⟩
  have ht : Commute t.val γ := by
    have ht : t.val ∈ glCentralizer γ := by
      rw [hT]
      exact t.property
    rwa [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at ht
  let b := q * φ t.val * q⁻¹
  have hcomm : b.val * diagonal d = diagonal d * b.val := by
    rw [← hq]
    have hm : (φ t.val).val * A = A * (φ t.val).val :=
      ((ht.map φ).map (Units.coeHom _)).eq
    simpa only [b, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left] using
      congrArg (fun M : Matrix (Fin n) (Fin n) E => q.val * M * q⁻¹.val) hm
  have hb : b.val = diagonal b.val.diag := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · rw [diagonal_apply_ne _ hij]
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) E => M i j) hcomm
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (d i)] at h
      have hz : b.val i j * (d j - d i) = 0 := by rw [mul_sub, h, sub_self]
      exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (hd.ne (Ne.symm hij)))
  have hu : IsUnit b.val.diag := Matrix.isUnit_diagonal.mp (hb ▸ b.isUnit)
  obtain ⟨a, ha⟩ := hu
  refine ⟨fun i => Units.map (Pi.evalMonoidHom (fun _ : Fin n => E) i) a, ?_⟩
  apply Units.ext
  simp only [inv_inv, diagonalUnits_val, Units.coe_map, Pi.evalMonoidHom_apply]
  exact hb.trans (congrArg Matrix.diagonal ha.symm)

private theorem continuous_baseChange {F E : Type u} [NormedField F] [NormedField E]
    [NormedAlgebra F E] (n : ℕ) :
    Continuous (baseChange F E n : GeneralLinear n F → GeneralLinear n E) := by
  refine Units.continuous_iff.mpr ⟨continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_⟩
  · exact (continuous_algebraMap F E).comp (Units.continuous_val.matrix_elem i j)
  · simp only [← map_inv, baseChange_apply_apply]
    exact (continuous_algebraMap F E).comp (Units.continuous_coe_inv.matrix_elem i j)

private theorem det_adjointDefectLowerMinor_baseChange {F E : Type u} [Field F] [Field E]
    [Algebra F E] {n : ℕ} (g : GeneralLinear n F) (e : LowerMatrixEntry n ↪ Fin n × Fin n) :
    (adjointDefectLowerMinor (baseChange F E n g) e).det =
      algebraMap F E (adjointDefectLowerMinor g e).det := by
  rw [RingHom.map_det]
  congr 1
  ext p q
  simp only [adjointDefectLowerMinor, Matrix.submatrix_apply, adjointDefectMatrix_apply,
    ← map_inv, baseChange_apply_apply]
  by_cases h : p.val = e q <;> simp [Matrix.one_apply, h]

/-- For compact families in a fixed rational torus and of conjugators, some
strictly lower projected adjoint minor controls the square root discriminant. -/
def GeneralLinearCompactTorusAdjointDiscriminantStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (T : WeylTorus F n)
    (S : Set T.val) (K : Set (GeneralLinear n F)), IsCompact S → IsCompact K →
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ S, ∀ k ∈ K, ∃ e : LowerMatrixEntry n ↪ Fin n × Fin n,
      Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant t.val)) ≤
        C * LocalField.residueNormalizedAbsoluteValue F (adjointDefectLowerMinor (k⁻¹ * t.val * k) e).det

set_option maxHeartbeats 450000 in
theorem generalLinearCompactTorusAdjointDiscriminant :
    GeneralLinearCompactTorusAdjointDiscriminantStatement.{u} := by
  intro F _ _ _ _ n T S K hS hK
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (GeneralLinear 0 F) := inferInstance
    refine ⟨1, zero_lt_one, fun t _ k _ => ⟨⟨Subtype.val, Subtype.val_injective⟩, ?_⟩⟩
    have ht : t.val = diagonalUnits (1 : Fin 0 → Fˣ) := Subsingleton.elim _ _
    rw [ht, weylDiscriminant_diagonalUnits]
    simp
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  obtain ⟨γ, hγ, hT⟩ := T.property
  let E := γ.val.charpoly.SplittingField
  let : NontriviallyNormedField E := LocalField.FiniteExtension.normedField F E
  let : NormedAlgebra F E := LocalField.FiniteExtension.normedAlgebra F E
  let φ := baseChange F E n
  obtain ⟨q, hq⟩ := exists_split_frame T hγ hT
  have hφ : Continuous φ := continuous_baseChange n
  let f (t : T.val) := q⁻¹ * φ t.val * q
  have hf : Continuous f := (hφ.comp continuous_subtype_val).const_mul q⁻¹ |>.mul_const q
  obtain ⟨B, hB⟩ := hS.bddAbove_image (continuous_glNorm.comp hf).continuousOn
  let M := max 1 B
  have hM : 1 ≤ M := le_max_left _ _
  let p (k : GeneralLinear n F) := (φ k)⁻¹ * q
  have hp : Continuous p := hφ.inv.mul_const q
  obtain ⟨C, _, hbound⟩ := generalLinearProjectedAdjointDiscriminantBound E n (p '' K)
    (hK.image hp) (M * M) (one_le_mul_of_one_le_of_one_le hM hM)
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm F (max 1 C)
  let absF := LocalField.residueNormalizedAbsoluteValue F
  refine ⟨absF c, AbsoluteValue.pos absF ?_, ?_⟩
  · exact norm_pos_iff.mp ((zero_lt_one.trans_le (le_max_left 1 C)).trans hc)
  intro t ht k hk
  obtain ⟨a, ha⟩ := hq t
  have hga : glNorm (diagonalUnits a) ≤ M := by
    have h : glNorm (f t) ≤ B := hB (Set.mem_image_of_mem (glNorm ∘ f) ht)
    have hft : f t = diagonalUnits a := ha
    rw [hft] at h
    exact h.trans (le_max_right _ _)
  have hRatio (i j : Fin n) : ‖(a i : E)‖ / ‖(a j : E)‖ ≤ M * M := by
    have hi := (norm_le_glNorm (diagonalUnits a) i i).trans hga
    have hj := (norm_inv_le_glNorm (diagonalUnits a) j j).trans hga
    rw [diagonalUnits_val, Matrix.diagonal_apply_eq] at hi
    rw [← map_inv, diagonalUnits_val, Matrix.diagonal_apply_eq, Pi.inv_apply,
      Units.val_inv_eq_inv_val, norm_inv] at hj
    rw [div_eq_mul_inv]
    exact mul_le_mul hi hj (inv_nonneg.mpr (norm_nonneg _)) (zero_le_one.trans hM)
  obtain ⟨e, he⟩ := hbound (p k) (Set.mem_image_of_mem p hk) a hRatio
  let g := k⁻¹ * t.val * k
  have hconj : p k * diagonalUnits a * (p k)⁻¹ = φ g := by
    rw [← (show f t = diagonalUnits a from ha)]
    simp [p, f, g, mul_assoc]
  have hdisc : weylDiscriminant (diagonalUnits a) =
      algebraMap F E (weylDiscriminant t.val) := by
    rw [← ha, weylDiscriminant_inv_mul_mul, weylDiscriminant_baseChange]
  let m := (adjointDefectLowerMinor g e).det
  rw [hconj, hdisc, det_adjointDefectLowerMinor_baseChange, norm_algebraMap', norm_algebraMap'] at he
  have hs : ‖weylDiscriminant t.val‖ ≤ ‖(c * m) ^ 2‖ := by
    rw [norm_pow, norm_mul]
    refine (Real.sqrt_le_left (by positivity)).mp (he.trans ?_)
    exact mul_le_mul_of_nonneg_right ((le_max_right 1 C).trans hc.le) (norm_nonneg _)
  have hs' : absF (weylDiscriminant t.val) ≤ absF ((c * m) ^ 2) :=
    LocalField.residueNormalizedAbsoluteValue_le_of_vle F
      ((Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation F) _ _).mpr
        ((LocalGalois.localNormedField_le F _ _).mp hs))
  refine ⟨e, (Real.sqrt_le_left
    (mul_nonneg (AbsoluteValue.nonneg _ _) (AbsoluteValue.nonneg _ _))).mpr ?_⟩
  simpa only [map_pow, map_mul] using hs'

end Langlands.BaseChange
