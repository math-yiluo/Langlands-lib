import Langlands.Stabilization.Local.WeightedCharacters.PlaceCharacter
import Langlands.Stabilization.Local.WeightedCharacters.PlaceTransferProof

/-! # Splitting of the semi-global endoscopic character -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open MeasureTheory Classical Finset

universe u v w k r i b t x a

namespace PlaceCharacter

private lemma sum_linear {M α : Type*} [AddCommGroup M] [Module ℂ M] (U : Finset α)
    (F : α → M → ℂ) (h : ∀ j, IsLinearMap ℂ (F j)) :
    IsLinearMap ℂ (fun f => ∑ j ∈ U, F j f) := by
  constructor
  · intro f g
    simp only [(h _).map_add, sum_add_distrib]
  · intro c f
    simp only [(h _).map_smul, smul_sum]

private lemma mul_linear {M : Type*} [AddCommGroup M] [Module ℂ M] (c : ℂ)
    {F : M → ℂ} (h : IsLinearMap ℂ F) : IsLinearMap ℂ (fun f => c * F f) := by
  constructor
  · intro f g
    rw [h.map_add, mul_add]
  · intro z f
    rw [h.map_smul, mul_smul_comm]

variable {W : Type k} [Group W] [TopologicalSpace W]
  {ι : Type t} [Fintype ι] {V : ι → Type w} [∀ v, Group (V v)] [∀ v, TopologicalSpace (V v)]
  {Λ : ι → Type x} [∀ v, Fintype (Λ v)] {Y : ι → Type b} {δ : (∀ v, Λ v) → ℝ}
  (D : PlaceCharacter.{u,v,w,k,r,i,b,t,x} W V Y δ) {H : Type a} [MeasurableSpace H]
  (μ : Measure H) (height : H → ∀ v, Y v)

private lemma stable_congr (j : ↥D.P.S) (q q' : ∀ j, (D.B j).Q) (h : q j = q' j) :
    D.stable μ height j q = D.stable μ height j q' := by
  refine sum_congr rfl fun l _ => sum_congr rfl fun s hs => ?_
  have he := (mem_filter.mp hs).2
  subst j
  simp only [term, h]

omit [∀ v, Fintype (Λ v)] in
private lemma integral_linear (hc : ∀ f, D.Converges μ height f)
    (l : {l // δ l ≠ 0}) (s : ↥(D.slice l).Q.S) :
    IsLinearMap ℂ (fun f => ∫ h, D.term height l s (fun j => D.transfer j f) h ∂μ) := by
  let F := fun f => D.term height l s (fun j => D.transfer j f)
  constructor
  · intro f g
    have he : F (f + g) = fun h => F f h + F g h := by
      funext h
      simp only [F, term, map_add]
    change ∫ h, F (f + g) h ∂μ = _
    rw [he, integral_add (hc f l s) (hc g l s)]
  · intro c f
    have he : F (c • f) = fun h => c • F f h := by
      funext h
      simp only [F, term, map_smul]
    change ∫ h, F (c • f) h ∂μ = _
    rw [he, integral_smul]

private lemma linear (hc : ∀ f, D.Converges μ height f) (j : ↥D.P.S) :
    IsLinearMap ℂ (fun f => D.transferred μ height f j) := by
  unfold transferred stable
  apply sum_linear
  intro l
  apply sum_linear
  intro s
  exact mul_linear _ (D.integral_linear μ height hc l s)

private lemma regroup (f : D.A.Q) :
    D.endoscopic μ height f = ∑ l : {l // δ l ≠ 0}, (D.slice l).Q.sum (fun s =>
      (D.slice l).X.e (δ l.val) s * ∫ h, D.term height l s (fun j => D.transfer j f) h ∂μ) := by
  unfold endoscopic CentreTranslates.sum transferred stable
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  conv_rhs => rw [← sum_fiberwise univ (D.slice l).parent]
  refine sum_congr rfl fun j _ => sum_congr rfl fun s hs => ?_
  have he := (mem_filter.mp hs).2
  subst j
  rw [(D.slice l).bottom, (D.slice l).upper]

omit [∀ v, Fintype (Λ v)] in
private lemma slice_formula (f : D.A.Q) (z : D.Input) (hz : D.Factors f z)
    (ht : D.Compatible f) (hc : D.Converges μ height f) (l : {l // δ l ≠ 0}) :
    Integrable (fun h => ∏ v, (D.localAt v (l.val v)).endoscopic (z v (l.val v))
      (height h v)) μ ∧
    (D.slice l).Q.sum (fun s => (D.slice l).X.e (δ l.val) s *
      ∫ h, D.term height l s (fun j => D.transfer j f) h ∂μ) =
      (δ l.val : ℂ) * ∫ h, ∏ v, (D.localAt v (l.val v)).endoscopic (z v (l.val v))
        (height h v) ∂μ := by
  let F := fun (h : H) (v : ι) => (D.localAt v (l.val v)).value (z v (l.val v)) (height h v)
  have he (s : ↥(D.slice l).Q.S) : D.term height l s (fun j => D.transfer j f) =
      fun h => (D.slice l).X.product (F h) s := by
    funext h
    rw [term, ht l s, hz l, PiTensorProduct.map_tprod, SemiGlobal.evaluate,
      PiTensorProduct.lift.tprod]
    rfl
  simp_rw [he]
  exact (placeTransfer (D.slice l).X).2.2.2 (δ l.val) μ F fun s => he s ▸ hc l s

private lemma factor (f : D.A.Q) (z : D.Input) (hz : D.Factors f z)
    (ht : D.Compatible f) (hc : D.Converges μ height f) :
    D.endoscopic μ height f = D.split μ height z := by
  rw [D.regroup, split, ← Fintype.sum_subtype_add_sum_subtype (fun l => δ l ≠ 0)]
  rw [sum_eq_zero (s := univ (α := {l // ¬ δ l ≠ 0})) (fun l _ => by
    rw [not_not.mp l.property, Complex.ofReal_zero, zero_mul]), add_zero]
  exact sum_congr rfl fun l _ => (D.slice_formula μ height f z hz ht hc l).2

end PlaceCharacter

theorem placeCharacter : PlaceCharacterStatement.{u,v,w,k,r,i,b,t,x,a} := by
  intro W _ _ ι _ V _ _ Λ _ Y δ D H _ μ height
  refine ⟨D.stable_congr μ height, ?_, ?_⟩
  · intro hc
    refine ⟨D.linear μ height hc, ?_⟩
    unfold PlaceCharacter.endoscopic CentreTranslates.sum
    apply PlaceCharacter.sum_linear
    intro j
    exact PlaceCharacter.mul_linear _ (D.linear μ height hc j)
  · intro f z hz ht hc
    have he := D.factor μ height f z hz ht hc
    refine ⟨fun l hl => (D.slice_formula μ height f z hz ht hc ⟨l, hl⟩).1, he, ?_⟩
    intro j _ hj
    rw [← he, eq_sub_iff_add_eq]
    unfold PlaceCharacter.endoscopic CentreTranslates.sum
    conv_rhs => rw [← add_sum_erase _ _ (mem_univ j), hj, one_mul]

end Langlands.Stabilization.Local.WeightedCharacters
