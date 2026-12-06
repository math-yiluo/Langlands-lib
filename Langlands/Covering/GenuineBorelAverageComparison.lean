import Langlands.Covering.UnitriangularTailAverage
import Langlands.Covering.GenuineBorelColumnLift
import Mathlib.MeasureTheory.Integral.Prod

/-! # Comparison of block averages with the upper unitriangular quotient integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open MeasureTheory Langlands.GeneralLinear Langlands.Global NumberField Multiplicative

universe u v

section Entries

variable {r a b : ℕ} {R : Type u} [CommRing R]

private def blockUpper (h : a + b = r) (C : Matrix (Fin a) (Fin b) R) : upperUnipotent r R :=
  ⟨blockUnipotent h C, blockUnipotent_mem_upperUnipotent h C⟩

private theorem blockUpper_entry (h : a + b = r) (C : Matrix (Fin a) (Fin b) R)
    (ij : UpperEntryPair r) : unitriangularEntryEquiv (blockUpper h C) ij =
      if hc : ij.val.1.val < a ∧ a ≤ ij.val.2.val then
        C ⟨ij.val.1.val, hc.1⟩ ⟨ij.val.2.val - a, by
          have hj : ij.val.2.val < r := ij.val.2.isLt
          have := hc.2
          omega⟩ else 0 := by
  obtain ⟨⟨i, j⟩, hij⟩ := ij
  obtain ⟨x, rfl⟩ := (blockCut h).surjective i
  obtain ⟨y, rfl⟩ := (blockCut h).surjective j
  change blockCut h x < blockCut h y at hij
  change (blockUnipotent h C).val (blockCut h x) (blockCut h y) = _
  rw [blockUnipotent_apply_blockCut]
  rcases x with x | x <;> rcases y with y | y
  · have hne : x ≠ y := fun he => hij.ne (he ▸ rfl)
    simp [y.isLt.not_ge, Matrix.one_apply_ne hne]
  · simp [x.isLt]
  · simp
  · have hne : x ≠ y := fun he => hij.ne (he ▸ rfl)
    simp [Matrix.one_apply_ne hne]

private def firstBlockColumn (z : Fin b) (Y : Fin a → R) : Matrix (Fin a) (Fin b) R :=
  Matrix.of fun i j => if j = z then Y i else 0

private theorem firstBlockColumn_entry (h : a + b = r) (hb : 0 < b) (Y : Fin a → R)
    (ij : UpperEntryPair r) : unitriangularEntryEquiv (blockUpper h (firstBlockColumn ⟨0, hb⟩ Y)) ij =
      if hj : ij.val.2.val = a then Y ⟨ij.val.1.val, by have := ij.property; omega⟩ else 0 := by
  rw [blockUpper_entry]
  by_cases hj : ij.val.2.val = a
  · have hi : ij.val.1.val < a := by have := ij.property; omega
    simp [hj, hi, firstBlockColumn, Fin.ext_iff]
  · split_ifs with hc
    · have hne : ij.val.2.val - a ≠ 0 := by omega
      simp [firstBlockColumn, Fin.ext_iff, hne]
    · rfl

private theorem blockUpper_sub_first_mem_tail (h : a + b = r) (hb : 0 < b)
    (C : Matrix (Fin a) (Fin b) R) :
    blockUpper h (C - firstBlockColumn ⟨0, hb⟩ (fun i => C i ⟨0, hb⟩)) ∈
      TailUpper R r (a + 1) := by
  intro ij hij
  rw [blockUpper_entry]
  split_ifs with hc
  · have hj : ij.val.2.val = a := by
      have := ij.property
      change ¬ (ij.val.1 < ij.val.2 ∧ a + 1 ≤ ij.val.2.val) at hij
      omega
    simp [firstBlockColumn, hj, Fin.ext_iff]
  · rfl

private abbrev TailEntry (r t : ℕ) := UnitriangularPatternEntry (tailUpperPattern (r := r) t)

private def tailEntryStep (h : a + b = r) (hb : 0 < b) : TailEntry r a ≃ TailEntry r (a + 1) ⊕ Fin a where
  toFun ij := if hj : a + 1 ≤ ij.val.val.2.val then .inl ⟨ij.val, ij.property.1, hj⟩
    else .inr ⟨ij.val.val.1.val, by
      have := ij.val.property
      have := ij.property.2
      omega⟩
  invFun := Sum.elim (fun ij => ⟨ij.val, ij.property.1, by have := ij.property.2; omega⟩)
    (fun i => ⟨⟨(⟨i.val, by change i.val < r; have := i.isLt; omega⟩,
      ⟨a, by change a < r; omega⟩), i.isLt⟩, i.isLt, le_rfl⟩)
  left_inv ij := by
    dsimp
    split_ifs with hj
    · rfl
    · have hj' : a = ij.val.val.2.val := by have := ij.property.2; omega
      exact Subtype.ext (Subtype.ext (Prod.ext rfl (Fin.ext hj')))
  right_inv := by
    rintro (ij | i)
    · have hj := ij.property.2
      simp [hj]
    · simp

private theorem tailColumnJoin (h : a + b = r) (hb : 0 < b) (x : TailUpper R r (a + 1))
    (Y : Fin a → R) :
    (((unitriangularPatternEquiv (tailUpperPattern a) (tailUpperTransitive a)).symm
      (Sum.elim (unitriangularPatternEquiv (tailUpperPattern (a + 1)) (tailUpperTransitive (a + 1)) x) Y ∘
        tailEntryStep h hb)).val) = x.val * blockUpper h (firstBlockColumn ⟨0, hb⟩ Y) := by
  apply unitriangularEntryEquiv.injective
  funext ij
  rw [unitriangularPatternEquiv_symm_entry, unitriangularEntryEquiv_mul, firstBlockColumn_entry]
  have hs : (∑ k : {k : Fin r // ij.val.1 < k ∧ k < ij.val.2},
      unitriangularEntryEquiv x.val ⟨(ij.val.1, k), k.property.1⟩ *
        unitriangularEntryEquiv (blockUpper h (firstBlockColumn ⟨0, hb⟩ Y))
          ⟨(k, ij.val.2), k.property.2⟩) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [firstBlockColumn_entry]
    split_ifs with hj
    · rw [x.property ⟨(ij.val.1, k), k.property.1⟩, zero_mul]
      intro hk
      have hk' : a + 1 ≤ k.val.val := hk.2
      have hkj : k.val.val < ij.val.2.val := k.property.2
      change ij.val.2.val = a at hj
      omega
    · exact mul_zero _
  rw [hs, add_zero, unitriangularPatternExtension]
  by_cases hj : a + 1 ≤ ij.val.2.val
  · have hne : ij.val.2.val ≠ a := by omega
    simp [tailUpperPattern, ij.property, show a ≤ ij.val.2.val by omega, tailEntryStep,
      show a < ij.val.2.val from hj, hne]
  · have hx : unitriangularEntryEquiv x.val ij = 0 := x.property ij fun hh => hj hh.2
    rw [hx, zero_add]
    by_cases hj' : ij.val.2.val = a
    · simp [tailUpperPattern, ij.property, tailEntryStep, hj']
    · have hn : ¬a ≤ ij.val.2.val := by omega
      simp [tailUpperPattern, ij.property, hn, hj']

end Entries

section Integrals

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  [TopologicalSpace E] [ContinuousMul E] {p : E →* AdelicGL K r} {s : RationalGL K r →* E}
  (U : UnipotentLiftFamily p s) (l : upperUnipotent r (Adeles K) →* E) (φ : E → ℂ)

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
private local instance : MeasurableSpace (AdeleQuotient K) := borel _
private local instance : BorelSpace (AdeleQuotient K) := ⟨rfl⟩
private local instance (a b : ℕ) : MeasurableSpace (Matrix (Fin a) (Fin b) (AdeleQuotient K)) := borel _
private local instance (a b : ℕ) : BorelSpace (Matrix (Fin a) (Fin b) (AdeleQuotient K)) := ⟨rfl⟩
private local instance (t : ℕ) : MeasurableSpace (TailUpper (Adeles K) r t) := borel _
private local instance (t : ℕ) : BorelSpace (TailUpper (Adeles K) r t) := ⟨rfl⟩
private local instance : MeasurableSpace (FullUpper (Adeles K) r) := borel _
private local instance : BorelSpace (FullUpper (Adeles K) r) := ⟨rfl⟩

variable (μ : Measure (Adeles K))

local notation "η" => μ.restrict (adeleCovolumeDomain K)
local notation "A[" t "]" => unitriangularTailAverage t μ l φ
local notation "chart" t =>
  unitriangularPatternHomeomorph (R := Adeles K) (tailUpperPattern (r := r) t) (tailUpperTransitive t)

variable (hμ : IsCovolumeOneAdeleHaar μ) (hc : Continuous l) (hφ : Continuous φ)

include hμ in
private theorem tail_chart_preserving (t : ℕ) :
    MeasurePreserving (chart t).symm (Measure.pi (fun _ : TailEntry r t => η))
      ((patternAdeleMeasure K (tailUpperPattern t) (tailUpperTransitive t) μ).restrict
        (patternAdeleDomain K (tailUpperPattern t) (tailUpperTransitive t))) := by
  have := hμ.1
  exact ⟨(chart t).symm.measurable, map_patternAdeleDomain K _ _ μ⟩

include hμ in
omit [TopologicalSpace E] [ContinuousMul E] in
private theorem tailAverage_entry (t : ℕ) (g : E) :
    A[t] g = ∫ X, φ (l ((chart t).symm X).val * g) ∂(Measure.pi (fun _ : TailEntry r t => η)) :=
  ((tail_chart_preserving μ hμ t).integral_comp (chart t).symm.toMeasurableEquiv.measurableEmbedding
    (fun x => φ (l x.val * g))).symm

include hμ in
private theorem measurePreserving_blockColumn {a b : ℕ} (z : Fin b) :
    MeasurePreserving (fun X : Fin a × Fin b → Adeles K => fun i => X (i, z))
      (Measure.pi fun _ => η) (Measure.pi fun _ : Fin a => η) := by
  have : IsProbabilityMeasure η := ⟨by
    rw [Measure.restrict_apply_univ, measure_adeleCovolumeDomain K hμ]⟩
  let e : Fin a ≃ {p : Fin a × Fin b // p.2 = z} :=
    { toFun := fun i => ⟨(i, z), rfl⟩
      invFun := fun p => p.val.1
      left_inv := fun _ => rfl
      right_inv := fun p => Subtype.ext (Prod.ext rfl p.property.symm) }
  have hsplit := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin a × Fin b => η)
    (fun p => p.2 = z)
  have hrestrict := measurePreserving_fst.comp hsplit
  exact (measurePreserving_piCongrLeft (fun _ : Fin a => η) e.symm).comp hrestrict

include hμ hc hφ in
private theorem tailAverage_step_integral {a b : ℕ} (h : a + b = r) (hb : 0 < b) (g : E) :
    A[a] g = ∫ Y, A[a + 1] (l (blockUpper h (firstBlockColumn ⟨0, hb⟩ Y)) * g)
      ∂(Measure.pi (fun _ : Fin a => η)) := by
  have : IsProbabilityMeasure η := ⟨by
    rw [Measure.restrict_apply_univ, measure_adeleCovolumeDomain K hμ]⟩
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : TailEntry r (a + 1) ⊕ Fin a => Adeles K)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : TailEntry r a => Adeles K) (tailEntryStep h hb).symm)
  have he : MeasurePreserving e
      ((Measure.pi (fun _ : TailEntry r (a + 1) => η)).prod (Measure.pi (fun _ : Fin a => η)))
      (Measure.pi fun _ => η) :=
    (measurePreserving_piCongrLeft (fun _ : TailEntry r a => η) (tailEntryStep h hb).symm).comp
      (measurePreserving_sumPiEquivProdPi_symm (fun _ => η))
  have heval (X : TailEntry r (a + 1) → Adeles K) (Y : Fin a → Adeles K) :
      ((chart a).symm (e (X, Y))).val = ((chart (a + 1)).symm X).val *
        blockUpper h (firstBlockColumn ⟨0, hb⟩ Y) := by
    have hentry : e (X, Y) = Sum.elim X Y ∘ tailEntryStep h hb := by
      funext ij
      obtain ⟨z, rfl⟩ := (tailEntryStep h hb).symm.surjective ij
      simp only [e, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply,
        Function.comp_apply, Equiv.apply_symm_apply]
      cases z <;> rfl
    rw [hentry]
    have hx : unitriangularPatternEquiv (tailUpperPattern (a + 1)) (tailUpperTransitive (a + 1))
        ((chart (a + 1)).symm X) = X := (chart (a + 1)).apply_symm_apply X
    change ((unitriangularPatternEquiv (tailUpperPattern a) (tailUpperTransitive a)).symm
      (Sum.elim X Y ∘ tailEntryStep h hb)).val = _
    simpa only [hx] using tailColumnJoin h hb ((chart (a + 1)).symm X) Y
  let F : (TailEntry r a → Adeles K) → ℂ := fun X => φ (l ((chart a).symm X).val * g)
  have hF : Integrable F (Measure.pi fun _ => η) :=
    (tail_chart_preserving μ hμ a).integrable_comp_of_integrable
      (integrableOn_unitriangularTail a μ l φ hμ hc hφ g)
  have hFe : Integrable (F ∘ e) _ := he.integrable_comp_of_integrable hF
  rw [tailAverage_entry l φ μ hμ]
  change ∫ X, F X ∂_ = _
  rw [← he.integral_comp' F]
  change ∫ X, (F ∘ e) X ∂_ = _
  rw [integral_prod_symm (F ∘ e) hFe]
  apply integral_congr_ae
  filter_upwards with Y
  rw [tailAverage_entry l φ μ hμ]
  apply integral_congr_ae
  filter_upwards with X
  simp only [Function.comp_apply, F, heval, map_mul, mul_assoc]

include hμ in
omit [TopologicalSpace E] [ContinuousMul E] in
private theorem tailAverage_eq_self {t : ℕ} (ht : r ≤ t) : A[t] = φ := by
  funext g
  have htriv (x : TailUpper (Adeles K) r t) : x.val = 1 := by
    apply unitriangularEntryEquiv.injective
    funext ij
    have hj : ij.val.2.val < r := ij.val.2.isLt
    rw [x.property ij (fun hp => (not_le_of_gt (hj.trans_le ht)) hp.2)]
    exact (Matrix.one_apply_ne ij.property.ne).symm
  unfold unitriangularTailAverage
  simp only [htriv, map_one, one_mul, integral_const, measureReal_def, Measure.restrict_apply_univ,
    patternAdeleMeasure_domain K _ _ μ hμ, ENNReal.toReal_one, one_smul]

variable [CompactSpace (AdeleQuotient K)]

include hμ in
private theorem blockAverage_entries {a b : ℕ} (h : a + b = r) (ψ : E → ℂ)
    (hψ : Continuous ψ) (hrat : ∀ (C : Matrix (Fin a) (Fin b) K) (g : E),
      ψ (U.lift h (ofAdd (C.map (Langlands.Global.diagonal K))) * g) = ψ g) (g : E) :
    blockUnipotentAverage (U.lift h) ψ g =
      ∫ X : Fin a × Fin b → Adeles K, ψ (U.lift h (ofAdd (Matrix.of fun i j => X (i, j))) * g)
        ∂(Measure.pi fun _ => η) := by
  have hrep (Y : Matrix (Fin a) (Fin b) (Adeles K)) :
      constantTermIntegrand (U.lift h) ψ g (matrixQuotientMap Y) = ψ (U.lift h (ofAdd Y) * g) := by
    obtain ⟨C, hC⟩ := exists_rational_of_matrixQuotientMap_eq
      (matrixQuotientMap_matrixLift (matrixQuotientMap Y)).symm
    unfold constantTermIntegrand
    rw [hC, ofAdd_add, map_mul, mul_assoc, hrat]
  have hcont : Continuous (constantTermIntegrand (U.lift h) ψ g) := by
    rw [← (isOpenQuotientMap_matrixQuotientMap (K := K) a b).continuous_comp_iff,
      show constantTermIntegrand (U.lift h) ψ g ∘ matrixQuotientMap = _ from funext hrep]
    exact hψ.comp (((U.continuous_lift h).comp continuous_ofAdd).mul continuous_const)
  have hm := measurePreserving_matrixQuotientMap_entries K hμ a b
  unfold blockUnipotentAverage
  rw [← hm.map_eq, integral_map hm.aemeasurable hcont.aestronglyMeasurable]
  simp only [hrep]

omit [ContinuousMul E] in
private theorem blockAverage_zero (h : r + 0 = r) (ψ : E → ℂ) :
    blockUnipotentAverage (U.lift h) ψ = ψ := by
  funext g
  have hmat (X : Matrix (Fin r) (Fin 0) (AdeleQuotient K)) :
      matrixLift X = (0 : Matrix (Fin r) (Fin 0) (Adeles K)) := by
    ext i j
    exact Fin.elim0 j
  simp only [blockUnipotentAverage, constantTermIntegrand, hmat, ofAdd_zero, map_one, one_mul,
    integral_const, measureReal_def, matrixQuotientHaar_univ, ENNReal.toReal_one, one_smul]

variable (hl : IsCompatibleBorelLift U l)
  (hlrat : ∀ x : upperUnipotent r K, l (rationalUpperUnipotent x) = s x.val)
  (hφrat : ∀ (x : upperUnipotent r K) (g : E), φ (l (rationalUpperUnipotent x) * g) = φ g)

include hμ hc hφ hl hlrat hφrat in
private theorem blockAverage_tail_step {a b : ℕ} (h : a + b = r) (hb : 0 < b) :
    blockUnipotentAverage (U.lift h) A[a + 1] = A[a] := by
  funext g
  have hr (C : Matrix (Fin a) (Fin b) K) (z : E) :
      A[a + 1] (U.lift h (ofAdd (C.map (Langlands.Global.diagonal K))) * z) = A[a + 1] z := by
    rw [U.lift_rational h]
    change A[a + 1] (s (blockUpper h C).val * z) = _
    rw [← hlrat (blockUpper h C)]
    exact unitriangularTailAverage_rational_mul (a + 1) μ l φ hφrat hμ (blockUpper h C) z
  rw [blockAverage_entries U μ hμ h A[a + 1]
    (continuous_unitriangularTailAverage (a + 1) μ l φ hμ hc hφ) hr g,
    tailAverage_step_integral l φ μ hμ hc hφ h hb g]
  let Φ : (Fin a → Adeles K) → ℂ := fun Y => A[a + 1] (l (blockUpper h (firstBlockColumn ⟨0, hb⟩ Y)) * g)
  have hΦ : Continuous Φ := by
    have hfirst : Continuous (fun Y : Fin a → Adeles K => firstBlockColumn (⟨0, hb⟩ : Fin b) Y) := by
      apply continuous_matrix
      intro i j
      by_cases hj : j = ⟨0, hb⟩
      · simpa only [firstBlockColumn, Matrix.of_apply, ite_eq_left hj] using
          (continuous_apply i : Continuous (fun Y : Fin a → Adeles K => Y i))
      · simpa only [firstBlockColumn, Matrix.of_apply, ite_eq_right hj] using
          (continuous_const : Continuous (fun _ : Fin a → Adeles K => (0 : Adeles K)))
    have he (Y : Fin a → Adeles K) :
        l (blockUpper h (firstBlockColumn ⟨0, hb⟩ Y)) = U.lift h (ofAdd (firstBlockColumn ⟨0, hb⟩ Y)) :=
      hl h (ofAdd _)
    unfold Φ
    simp only [he]
    exact (continuous_unitriangularTailAverage (a + 1) μ l φ hμ hc hφ).comp
      (((U.continuous_lift h).comp (continuous_ofAdd.comp hfirst)).mul continuous_const)
  have hm := measurePreserving_blockColumn (a := a) μ hμ (⟨0, hb⟩ : Fin b)
  change _ = ∫ Y, Φ Y ∂_
  rw [← hm.map_eq, integral_map hm.aemeasurable hΦ.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with X
  let C : Matrix (Fin a) (Fin b) (Adeles K) := Matrix.of fun i j => X (i, j)
  let Y : Fin a → Adeles K := fun i => C i ⟨0, hb⟩
  let B := firstBlockColumn (⟨0, hb⟩ : Fin b) Y
  let x : TailUpper (Adeles K) r (a + 1) := ⟨blockUpper h (C - B), blockUpper_sub_first_mem_tail h hb C⟩
  have hC : ofAdd C = ofAdd (C - B) * ofAdd B := by rw [← ofAdd_add, sub_add_cancel]
  have hLeft : U.lift h (ofAdd (C - B)) = l x.val := (hl h (ofAdd (C - B))).symm
  have hRight : U.lift h (ofAdd B) = l (blockUpper h B) := (hl h (ofAdd B)).symm
  change A[a + 1] (U.lift h (ofAdd C) * g) = A[a + 1] (l (blockUpper h B) * g)
  rw [hC, map_mul, hLeft, hRight, mul_assoc]
  exact unitriangularTailAverage_tail_mul (a + 1) μ l φ hφrat hμ x _

include hμ hc hφ hl hlrat hφrat in
private theorem blockAverage_fold (m : ℕ) (hm : m ≤ r) :
    (List.ofFn (Fin.castLE hm)).foldl
      (fun Ψ (k : Fin r) => blockUnipotentAverage (U.lift (Nat.sub_add_cancel k.isLt.le)) Ψ) φ =
      A[r + 1 - m] := by
  induction m with
  | zero =>
    rw [List.ofFn_zero, List.foldl_nil]
    exact (tailAverage_eq_self l φ μ hμ (by omega)).symm
  | succ m ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_concat]
    have hcast : Fin.castLE hm ∘ Fin.castSucc = Fin.castLE (show m ≤ r by omega) := rfl
    rw [show (fun i => Fin.castLE hm (Fin.castSucc i)) = _ from hcast, ih]
    by_cases hz : m = 0
    · subst m
      simpa only [Fin.val_castLE, Fin.val_last, Nat.sub_zero, Nat.add_sub_cancel,
        tailAverage_eq_self l φ μ hμ (show r ≤ r + 1 by omega),
        tailAverage_eq_self l φ μ hμ le_rfl] using blockAverage_zero U (Nat.add_zero r) φ
    · have hindex : r + 1 - m = (r - m) + 1 := by omega
      have hnext : r + 1 - (m + 1) = r - m := by omega
      simp only [Fin.val_castLE, Fin.val_last, hindex, hnext]
      exact blockAverage_tail_step U l φ μ hμ hc hφ hl hlrat hφrat
        (Nat.sub_add_cancel (by omega) : r - m + m = r) (by omega)

/-- The integral over the full upper unitriangular entry box with its restricted entry measure. -/
def borelPatternIntegral (g : E) : ℂ :=
  ∫ x in patternAdeleDomain K fullUpperPattern fullUpperTransitive,
    φ (l x.val * g) ∂(patternAdeleMeasure K fullUpperPattern fullUpperTransitive μ)

include hμ hc hφ hl hlrat hφrat in
/-- For a compatible continuous lift, the iterated block averages of a continuous rationally
invariant function equal its integral over the full upper unitriangular fundamental domain. -/
theorem borelConstantTerm_eq_patternIntegral (g : E) :
    borelConstantTerm U φ g = borelPatternIntegral l φ μ g := by
  have hfold := blockAverage_fold U l φ μ hμ hc hφ hl hlrat hφrat r le_rfl
  have hf : borelConstantTerm U φ = A[1] := by
    simpa [borelConstantTerm, List.ofFn_id] using hfold
  rw [hf]
  have hpattern : tailUpperPattern (r := r) 1 = fullUpperPattern := by
    funext i j
    apply propext
    exact ⟨And.left, fun h => ⟨h, by change i.val < j.val at h; omega⟩⟩
  let dFull : DecidableRel (fullUpperPattern (r := r)) := inferInstance
  have hcongr (P : Fin r → Fin r → Prop) [dP : DecidableRel P]
      (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j) (h : P = fullUpperPattern) :
      (∫ x in patternAdeleDomain K P hP, φ (l x.val * g) ∂(patternAdeleMeasure K P hP μ)) =
        ∫ x in patternAdeleDomain K fullUpperPattern fullUpperTransitive,
          φ (l x.val * g) ∂(patternAdeleMeasure K fullUpperPattern fullUpperTransitive μ) := by
    subst P
    have hd : dP = dFull := Subsingleton.elim _ _
    subst dP
    rfl
  exact hcongr _ _ hpattern

end Integrals

end Langlands.Covering.GenuineAutomorphic
