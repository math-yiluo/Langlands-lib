import Langlands.Covering.KazhdanPatterson.KPStarPullbackTest
import Langlands.BaseChange.SquareIntegrableCharacterDiscriminantBound
import Langlands.Analysis.FiniteCharacterAverage

/-! # A uniform bound on the regular character root sum -/

noncomputable section

namespace Langlands.KazhdanPatterson

open JacquetLanglands BaseChange _root_.Polynomial

/-- Over any field, a regular semisimple matrix in rank `r` has at most `n^r`
distinct `n`th roots for positive `n`. -/
theorem kpRegularRootCard {F : Type} [Field F] {r n : ℕ} (hn : 0 < n)
    {y : GeneralLinear r F} (hy : IsRegularSemisimple y) :
    Finite {t : GeneralLinear r F // t ^ n = y} ∧
      Nat.card {t : GeneralLinear r F // t ^ n = y} ≤ n ^ r := by
  classical
  let E := AlgebraicClosure F
  let φ : GeneralLinear r F →* GeneralLinear r E :=
    Matrix.GeneralLinearGroup.map (algebraMap F E)
  let A := (φ y).val
  have hsep : A.charpoly.Separable := by
    change (y.val.map (algebraMap F E)).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact hy.map
  obtain ⟨w,d,hd,hw⟩ := WeylTorus.exists_mul_eq_diagonal_mul A hsep (IsAlgClosed.splits _)
  let T := {t : GeneralLinear r F // t ^ n = y}
  let b : T → GeneralLinear r E := fun t => w * φ t.val * w⁻¹
  have hb (t : T) : ((b t) ^ n).val = Matrix.diagonal d := by
    rw [show (b t) ^ n = w * φ y * w⁻¹ by
      rw [← t.property, map_pow φ]
      exact conj_pow (a := w) (b := φ t.val) (i := n)]
    change w.val * A * (w⁻¹).val = Matrix.diagonal d
    rw [hw, mul_assoc, Units.mul_inv, mul_one]
  have he (t : T) : (b t).val = Matrix.diagonal (b t).val.diag := by
    apply WeylTorus.eq_diagonal_of_commute_diagonal hd
    rw [← hb t]
    exact congrArg Units.val ((Commute.refl (b t)).pow_right n).eq
  let S := fun i => nthRootsFinset n (d i)
  have hmem (t : T) (i : Fin r) : (b t).val.diag i ∈ S i := by
    apply (mem_nthRootsFinset hn _).mpr
    have h := hb t
    rw [Units.val_pow_eq_pow_val, he t, Matrix.diagonal_pow] at h
    simpa only [Matrix.diagonal_apply_eq, Pi.pow_apply] using congrArg (fun M => M i i) h
  let f : T → ∀ i, ↥(S i) := fun t i => ⟨_,hmem t i⟩
  have hf : Function.Injective f := by
    intro s t h
    have hst : (b s).val.diag = (b t).val.diag :=
      funext fun i => congrArg Subtype.val (congrFun h i)
    have heq : b s = b t := Units.ext ((he s).trans
      ((congrArg Matrix.diagonal hst).trans (he t).symm))
    have hφ : φ s.val = φ t.val := mul_left_cancel (mul_right_cancel heq)
    apply Subtype.ext
    apply Units.ext
    ext i j
    apply (algebraMap F E).injective
    exact congrArg (fun x => x.val i j) hφ
  have : Finite T := Finite.of_injective f hf
  refine ⟨this,(Nat.card_le_card_of_injective f hf).trans ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  calc
    _ ≤ ∏ _i : Fin r, n := by
      refine Finset.prod_le_prod ?_
      intro i _
      rw [Fintype.card_coe, show S i = _ from nthRootsFinset_def n (d i)]
      exact (Multiset.toFinset_card_le _).trans (card_nthRoots n _)
    _ = _ := by simp

/-- Uniform boundedness of the numerator in the star transfer formula for a
discrete series, allowing any weights of absolute value one. -/
def KPRegularRootBoundStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (r n : ℕ), 0 < n →
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GeneralLinear r F) V)
      (hπ : IsSquareIntegrable π), π.IsIrreducible →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : GeneralLinear r F, IsRegularSemisimple y →
      ∀ b z : GeneralLinear r F → ℂ,
      (∀ t, t ^ n = y → HasCharacterValue π hπ.isAdmissible t (b t)) →
      (∀ t, t ^ n = y → ‖z t‖ = 1) →
      ‖∑ᶠ (t : GeneralLinear r F) (_ : t ^ n = y),
        (kpWeylDiscriminantFactor t : ℂ) * b t * z t‖ ≤ B

theorem kpRegularRootBound : KPRegularRootBoundStatement := by
  intro F _ _ _ _ _ r n hn
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  intro V _ _ π hπ hi
  obtain ⟨C,hC⟩ := squareIntegrableCharacterDiscriminantBound F r π hπ hi
  refine ⟨(↑(n ^ r : ℕ) : ℝ) * max C 0, by positivity, ?_⟩
  intro y hy b z hb hz
  let T := {t : GeneralLinear r F // t ^ n = y}
  obtain ⟨ht,hcard⟩ := kpRegularRootCard hn hy
  let : Fintype T := Fintype.ofFinite _
  rw [← finsum_subtype_eq_finsum_cond (f := fun t => (kpWeylDiscriminantFactor t : ℂ) * b t * z t),
    finsum_eq_sum_of_fintype]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _t : T, max C 0 := by
      refine Finset.sum_le_sum fun t _ => ?_
      have hr := kpRegular_of_regular_pow (show IsRegularSemisimple (t.val ^ n) by rw [t.property]; exact hy)
      rw [norm_mul, hz t.val t.property, mul_one, norm_mul, Complex.norm_real,
        kpWeylDiscriminantFactor, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm]
      exact (hC t.val _ hr (hb t.val t.property)).trans (le_max_left _ _)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (le_max_right _ _)

#check KPRegularRootBoundStatement
end Langlands.KazhdanPatterson
