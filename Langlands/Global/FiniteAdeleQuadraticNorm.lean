import Langlands.Algebra.CentralSimple.LandherrHensel
import Langlands.Algebra.CentralSimple.LandherrIntegrality
import Langlands.Global.AdelicFunctoriality.CompletedTensorComparisonProof
import Langlands.Global.AdelicFunctoriality.FiniteAdeleTensorEquiv
import Langlands.Global.AdelicFunctoriality.IdeleNormLift
import Langlands.Global.FiniteAlgebraAdelicCoordinates

/-! # Integral quadratic norm equations at almost all finite places -/

noncomputable section

open NumberField IsDedekindDomain Polynomial IsLocalRing Filter
open scoped NumberField TensorProduct Valued

set_option autoImplicit false

namespace Langlands.Global

open AdelicFunctoriality FiniteAlgebraAdelicCoordinates
open scoped FiniteExtension FiniteAdeleExtension

private theorem exists_integral_binaryNorm (O : Type*) [CommRing O]
    [HenselianLocalRing O] [Finite (ResidueField O)] {a b : O}
    (ha : IsUnit a) (hb : IsUnit b) (h2 : IsUnit (2 : O)) :
    ∃ x y : O, x ^ 2 - a * y ^ 2 = b := by
  classical
  let k := ResidueField O
  let : Fintype k := Fintype.ofFinite k
  have hak : residue O a ≠ 0 := (residue_ne_zero_iff_isUnit _).mpr ha
  have hbk : residue O b ≠ 0 := (residue_ne_zero_iff_isUnit _).mpr hb
  have h2k : (2 : k) ≠ 0 := by
    have h := (residue_ne_zero_iff_isUnit (2 : O)).mpr h2
    rwa [map_ofNat] at h
  have hchar : ringChar k ≠ 2 := by
    intro h
    apply h2k
    let : CharP k 2 := h ▸ ringChar.charP k
    exact CharP.cast_eq_zero k 2
  have hf : (X ^ 2 - C (residue O b)).degree = 2 := by
    rw [degree_sub_C (by rw [degree_X_pow]; norm_num), degree_X_pow]
    rfl
  have hg : (-C (residue O a) * X ^ 2).degree = 2 := by
    rw [degree_mul, degree_neg, degree_C hak, degree_X_pow, zero_add]
    rfl
  obtain ⟨x₀, y₀, hxy⟩ :=
    FiniteField.exists_root_sum_quadratic hf hg (FiniteField.odd_card_of_char_ne_two hchar)
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_mul, eval_neg] at hxy
  obtain ⟨x₁, rfl⟩ := residue_surjective x₀
  obtain ⟨y₁, rfl⟩ := residue_surjective y₀
  have hev (c z : O) : (X ^ 2 - C c : O[X]).eval z = z ^ 2 - c := by simp
  have hder (c z : O) : (X ^ 2 - C c : O[X]).derivative.eval z = 2 * z := by
    rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X]
    norm_num
  by_cases hx₁ : residue O x₁ = 0
  · have hy₁ : residue O y₁ ≠ 0 := by
      intro hy
      rw [hx₁, hy] at hxy
      apply hbk
      linear_combination -hxy
    obtain ⟨ai, hai⟩ := ha.exists_left_inv
    let f : O[X] := X ^ 2 - C (ai * (x₁ ^ 2 - b))
    have hm : f.Monic := monic_X_pow_sub_C _ (by norm_num)
    have he : f.eval y₁ ∈ maximalIdeal O := by
      change (X ^ 2 - C (ai * (x₁ ^ 2 - b))).eval y₁ ∈ maximalIdeal O
      rw [← residue_eq_zero_iff, hev, map_sub, map_mul, map_sub, map_pow, map_pow]
      have hai' : residue O ai * residue O a = 1 := by rw [← map_mul, hai, map_one]
      linear_combination -(residue O ai) * hxy - (residue O y₁ ^ 2) * hai'
    have hd : IsUnit (f.derivative.eval y₁) := by
      change IsUnit ((X ^ 2 - C (ai * (x₁ ^ 2 - b))).derivative.eval y₁)
      rw [hder, ← residue_ne_zero_iff_isUnit, map_mul, map_ofNat]
      exact mul_ne_zero h2k hy₁
    obtain ⟨y, hy, _⟩ := HenselianLocalRing.is_henselian f hm y₁ he hd
    have hy' : y ^ 2 = ai * (x₁ ^ 2 - b) := by
      have h := hy.eq_zero
      change (X ^ 2 - C (ai * (x₁ ^ 2 - b))).eval y = 0 at h
      exact sub_eq_zero.mp ((hev _ _).symm.trans h)
    refine ⟨x₁, y, ?_⟩
    rw [hy', ← mul_assoc, mul_comm a ai, hai, one_mul]
    ring
  · let f : O[X] := X ^ 2 - C (b + a * y₁ ^ 2)
    have hm : f.Monic := monic_X_pow_sub_C _ (by norm_num)
    have he : f.eval x₁ ∈ maximalIdeal O := by
      change (X ^ 2 - C (b + a * y₁ ^ 2)).eval x₁ ∈ maximalIdeal O
      rw [← residue_eq_zero_iff, hev, map_sub, map_add, map_mul, map_pow, map_pow]
      linear_combination hxy
    have hd : IsUnit (f.derivative.eval x₁) := by
      change IsUnit ((X ^ 2 - C (b + a * y₁ ^ 2)).derivative.eval x₁)
      rw [hder, ← residue_ne_zero_iff_isUnit, map_mul, map_ofNat]
      exact mul_ne_zero h2k hx₁
    obtain ⟨x, hx, _⟩ := HenselianLocalRing.is_henselian f hm x₁ he hd
    have hx' : x ^ 2 = b + a * y₁ ^ 2 := by
      have h := hx.eq_zero
      change (X ^ 2 - C (b + a * y₁ ^ 2)).eval x = 0 at h
      exact sub_eq_zero.mp ((hev _ _).symm.trans h)
    refine ⟨x, y₁, ?_⟩
    rw [hx']
    ring

universe u

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private theorem finiteAdeleTensorEquiv_eval (z : FiniteAdeles K ⊗[K] L)
    (v : FinitePlace K) (w : FinitePlacesAbove L v) :
    finiteTensorMap v (evalTensor v z) w = finiteAdeleTensorEquiv K L z w.1 := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
      rw [evalTensor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, finiteTensorMap_tmul,
        finiteAdeleTensorEquiv_tmul_apply, completionMap_under_eq v w.1]
      rfl
  | add x y hx hy =>
      simp only [map_add, Pi.add_apply, hx, hy]
      rfl

/-- Over a number field extension, the unit-coefficient quadratic norm equation can be
solved by finite adelic coordinates at almost every completion of the base field. -/
theorem exists_eventually_quadraticNorm_finiteAdele (d : K) (b : L) (hd : d ≠ 0) (hb : b ≠ 0) :
    ∃ X Y : FiniteAdeles K ⊗[K] L,
      ∀ᶠ v : FinitePlace K in cofinite,
        evalTensor v X ^ 2 - algebraMap K (FiniteCompletion K v ⊗[K] L) d *
          evalTensor v Y ^ 2 = (1 : FiniteCompletion K v) ⊗ₜ[K] b := by
  classical
  let good (w : FinitePlace L) := w.valuation L (algebraMap K L d) = 1 ∧
    w.valuation L b = 1 ∧ w.valuation L 2 = 1
  have hbad : {w : FinitePlace L | ¬ good w}.Finite := by
    apply ((CentralSimple.Landherr.finite_setOf_valuation_ne_one
      ((_root_.map_ne_zero (algebraMap K L)).mpr hd)).union
      ((CentralSimple.Landherr.finite_setOf_valuation_ne_one hb).union
        (CentralSimple.Landherr.finite_setOf_valuation_ne_one (two_ne_zero : (2 : L) ≠ 0)))).subset
    intro w hw
    simpa only [Set.mem_union, Set.mem_ofPred_eq, good, not_and_or] using hw
  have hex (w : FinitePlace L) :
      ∃ z : w.adicCompletionIntegers L × w.adicCompletionIntegers L,
        good w → (z.1 : FiniteCompletion L w) ^ 2 -
          algebraMap L (FiniteCompletion L w) (algebraMap K L d) *
            (z.2 : FiniteCompletion L w) ^ 2 = algebraMap L (FiniteCompletion L w) b := by
    by_cases hw : good w
    · let O := w.adicCompletionIntegers L
      let : HenselianLocalRing O := adicCompletionIntegers_henselian (𝓞 L) L w
      let q := algebraMap L (FiniteCompletion L w)
      have hval (z : L) : Valued.v (q z) = w.valuation L z :=
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w z
      have hmem {z : L} (hz : w.valuation L z = 1) : q z ∈ O :=
        (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 L) L w).mpr ((hval z).trans hz).le
      let a' : O := ⟨q (algebraMap K L d), hmem hw.1⟩
      let b' : O := ⟨q b, hmem hw.2.1⟩
      have ha' : IsUnit a' := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr
        ((hval _).trans hw.1)
      have hb' : IsUnit b' := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr
        ((hval _).trans hw.2.1)
      have h2 : IsUnit (2 : O) := by
        apply HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr
        change Valued.v (2 : FiniteCompletion L w) = 1
        rw [← map_ofNat q 2, hval]
        exact hw.2.2
      obtain ⟨x, y, hxy⟩ := exists_integral_binaryNorm O ha' hb' h2
      exact ⟨(x, y), fun _ => congrArg Subtype.val hxy⟩
    · exact ⟨(0, 0), fun h => (hw h).elim⟩
  choose z hz using hex
  let x : FiniteAdeles L :=
    ⟨fun w => (z w).1, Eventually.of_forall fun w => (z w).1.property⟩
  let y : FiniteAdeles L :=
    ⟨fun w => (z w).2, Eventually.of_forall fun w => (z w).2.property⟩
  let e := finiteAdeleTensorEquiv K L
  refine ⟨e.symm x, e.symm y, ?_⟩
  have hp : ∀ᶠ v : FinitePlace K in cofinite,
      v ∉ (fun w : FinitePlace L => w.under (𝓞 K)) '' {w | ¬ good w} := by
    refine eventually_cofinite.mpr ?_
    simp only [not_not, Set.ofPred_mem_eq]
    exact hbad.image fun w => w.under (𝓞 K)
  filter_upwards [hp] with v hv
  apply ((completedTensorComparison K L).1 v).1
  funext w
  have hgood : good w.1 := by
    by_contra hn
    exact hv ⟨w.1, hn, HeightOneSpectrum.ext (w.1.asIdeal.over_def v.asIdeal).symm⟩
  have hscalar : finiteTensorMap v (algebraMap K (FiniteCompletion K v ⊗[K] L) d) w =
      algebraMap L (FiniteCompletion L w.1) (algebraMap K L d) := by
    rw [← (Algebra.TensorProduct.includeRight : L →ₐ[K] FiniteCompletion K v ⊗[K] L).commutes d]
    exact finiteTensorMap_one_tmul v (algebraMap K L d) w
  rw [map_sub, map_mul, map_pow, map_pow, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply,
    finiteAdeleTensorEquiv_eval, finiteAdeleTensorEquiv_eval, finiteTensorMap_one_tmul, hscalar]
  change (e (e.symm x) w.1) ^ 2 -
    algebraMap L (FiniteCompletion L w.1) (algebraMap K L d) * (e (e.symm y) w.1) ^ 2 = _
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  exact hz w.1 hgood

end Langlands.Global
