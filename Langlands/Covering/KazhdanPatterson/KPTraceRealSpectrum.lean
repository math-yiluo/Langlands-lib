import Langlands.Covering.KazhdanPatterson.KPTraceRealSplitMatch
import Langlands.Covering.KazhdanPatterson.KPTraceSpinOrbitalTwo
import Langlands.BaseChange.RegularSemisimpleOrbit

/-! # Spectra for the real spin orbital comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open GeneralLinear KTheory NumberField WeilHilbertSymbol BaseChange TraceFormula QuotientIntegration
open JacquetLanglands _root_.MeasureTheory _root_.MeasureTheory.Measure
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open scoped Classical CompactlySupported Matrix.Norms.Operator
attribute [local instance] trivialCoefficientAction realSpinKPTopology realSpinKP_isTopologicalGroup
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
open _root_.Polynomial
open scoped ComplexConjugate

variable {m : ℕ} {c : ℤ}
local notation "G" => GeneralLinear m ℝ
local notation "H" => GeneralLinear m ℂ
local notation "φ" => Complex.ofRealHom

/-- An ordered list of all the complex roots of the characteristic polynomial
of a real invertible matrix, with nonzero entries and distinct squares. -/
def RealSpinSpectrum (x : G) (z : Fin m → ℂ) : Prop :=
  x.val.charpoly.map φ = ∏ i, (X - C (z i)) ∧
  (∀ i, z i ≠ 0) ∧ Function.Injective (z ^ 2)

namespace RealSpinSpectrum
variable {x : GeneralLinear m ℝ} {z : Fin m → ℂ}

theorem of_diagonal {g : H} {w : Fin m → ℂˣ}
    (hg : g⁻¹ * Matrix.GeneralLinearGroup.map φ x * g = diagonalUnits w)
    (hw : Function.Injective (w ^ 2)) : RealSpinSpectrum x (fun i => (w i : ℂ)) := by
  refine ⟨?_, fun i => (w i).ne_zero, fun i j hij => hw (Units.ext ?_)⟩
  · rw [← Matrix.charpoly_map]
    change (Matrix.GeneralLinearGroup.map φ x).val.charpoly = _
    rw [← BaseChange.charpoly_conj g, hg, diagonalUnits_val, Matrix.charpoly_diagonal]
  · simpa only [Pi.pow_apply, Units.val_pow_eq_pow_val] using hij

theorem injective (h : RealSpinSpectrum x z) : Function.Injective z :=
  fun i j hij => h.2.2 (by simp only [Pi.pow_apply, hij])

theorem regular (h : RealSpinSpectrum x z) : IsRegularSemisimple x := by
  change x.val.charpoly.Separable
  rw [← Polynomial.separable_map φ, h.1, separable_prod_X_sub_C_iff]
  exact h.injective

theorem regular_sq (h : RealSpinSpectrum x z) : IsRegularSemisimple (x ^ 2) := by
  let w := fun i => Units.mk0 (z i) (h.2.1 i)
  let y := Matrix.GeneralLinearGroup.map φ x
  have hc : (diagonalUnits w).val.charpoly = y.val.charpoly := by
    rw [diagonalUnits_val, Matrix.charpoly_diagonal]
    change _ = (x.val.map φ).charpoly
    rw [Matrix.charpoly_map, h.1]
    rfl
  have hr : y.val.charpoly.Separable := by
    rw [← hc]
    exact (kp_isRegularSemisimple_diagonalUnits_iff _).mpr
      (fun _ _ e => h.injective (congrArg Units.val e))
  obtain ⟨g,hg⟩ := exists_matrix_conj_of_charpoly_eq_of_separable _ _ hr hc
  refine kpTrace_regular_square_of_diagonal (p := g⁻¹) (w := w) ?_ ?_
  · rw [inv_inv]
    exact Units.ext hg
  · intro i j hij
    exact h.2.2 (congrArg Units.val hij)

theorem exists_conj_index (h : RealSpinSpectrum x z) (i : Fin m) : ∃ j, z j = conj (z i) := by
  have he := congrArg (Polynomial.map (conj : ℂ →+* ℂ)) h.1
  have hφ : (conj : ℂ →+* ℂ).comp φ = φ := by
    ext t
    exact Complex.conj_ofReal _
  rw [Polynomial.map_map, hφ, h.1] at he
  simp only [Polynomial.map_prod, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C] at he
  have hz : (∏ j, (X - C (z j))).eval (conj (z i)) = 0 := by
    rw [he, eval_prod, Finset.prod_eq_zero_iff]
    exact ⟨i, Finset.mem_univ _, by simp⟩
  rw [eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨j,_,hj⟩ := hz
  exact ⟨j, (sub_eq_zero.mp (by simpa only [eval_sub, eval_X, eval_C] using hj)).symm⟩

theorem exists_pair (h : RealSpinSpectrum x z) (hn : ¬ ∀ i, (z i).im = 0) :
    ∃ i j, i < j ∧ z j = conj (z i) ∧ (z i).im ≠ 0 ∧ (z i).re ≠ 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp hn
  obtain ⟨j,hj⟩ := h.exists_conj_index i
  have hij : i ≠ j := by
    rintro rfl
    exact hi (Complex.conj_eq_iff_im.mp hj.symm)
  have hr : (z i).re ≠ 0 := by
    intro he
    have hji : z j = -z i := by rw [hj]; exact Complex.ext (by simp [he]) (by simp)
    exact hij (h.2.2 (by simp only [Pi.pow_apply, hji, neg_sq]))
  rcases hij.lt_or_gt with hlt | hlt
  · exact ⟨i,j,hlt,hj,hi,hr⟩
  · exact ⟨j,i,hlt,by simp [hj],by simp [hj,hi],by simp [hj,hr]⟩

theorem match_of_real [NeZero m] (h : RealSpinSpectrum x z) (hr : ∀ i, (z i).im = 0)
    {f : C_c(G,ℂ)} {u : (realSpinKPCocycle m c).Extension → ℂ}
    (hf : (realSpinKPModel m c).IsAbelPair f u) :
    RealSpinMatchAt c f u x (kpTraceRealRootSign z) := by
  have he (i) : ((z i).re : ℂ) = z i := Complex.ext rfl (hr i).symm
  let a : Fin m → ℝˣ := fun i => Units.mk0 (z i).re (fun hi => h.2.1 i
    (by rw [← he i, hi, Complex.ofReal_zero]))
  have ha : Function.Injective a := fun i j e => h.injective (by
    rw [← he i, ← he j, show (z i).re = (z j).re from congrArg Units.val e])
  have ha' : Function.Injective (a ^ 2) := by
    intro i j e
    have hsq : (z i).re ^ 2 = (z j).re ^ 2 := congrArg Units.val e
    apply h.2.2
    rw [Pi.pow_apply, Pi.pow_apply, ← he i, ← he j, ← Complex.ofReal_pow,
      ← Complex.ofReal_pow, hsq]
  have hc : (diagonalUnits a).val.charpoly = x.val.charpoly := by
    apply Polynomial.map_injective φ Complex.ofReal_injective
    rw [h.1, diagonalUnits_val, Matrix.charpoly_diagonal, Polynomial.map_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact congrArg (fun t => X - C t) (he i)
  obtain ⟨g,hg⟩ := exists_matrix_conj_of_charpoly_eq_of_separable _ _ h.regular hc
  apply RealSpinMatchAt.of_conj g⁻¹
  have hz : kpTraceRealRootSign z = kpTraceSplitSign a := by
    rw [← kpTraceRealRootSign_split a ha]
    exact congrArg kpTraceRealRootSign (funext fun i => (he i).symm)
  rw [inv_inv, show g * x * g⁻¹ = diagonalUnits a from Units.ext hg, hz]
  exact hf.match_diagonal a ha'

end RealSpinSpectrum

end Langlands.KazhdanPatterson
