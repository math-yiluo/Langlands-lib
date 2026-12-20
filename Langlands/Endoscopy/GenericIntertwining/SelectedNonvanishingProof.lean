import Langlands.Endoscopy.GenericIntertwining.SelectedNonvanishing
import Langlands.Representation.Induction.CompactQuotientCutoff
import Langlands.Representation.Induction.CentralEvaluation
import Langlands.Representation.Plancherel.StandardIntertwiningNonvanishing

noncomputable section

open MeasureTheory Topology
open scoped Classical

namespace Langlands.Endoscopy.GenericIntertwining

open Induction Plancherel.StandardIntertwining

universe g r v

set_option backward.isDefEq.respectTransparency.types false

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {D E : Parabolic G} (w : Lift D E)

private def cell (y : E.N) : G := w.rep⁻¹ * (y : G) * w.rep

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem cell_one : cell w 1 = 1 := by simp [cell]

omit [LocallyCompactSpace G] in
private theorem cell_continuous : Continuous (cell w) := by
  unfold cell
  fun_prop

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem cell_class {Q : Subgroup G} (hN : D.N ≤ Q) {y z : E.N}
    (h : (Quotient.mk _ z : w.domain) = Quotient.mk _ y) :
    quotientMap Q (cell w z) = quotientMap Q (cell w y) := by
  have hzy : y * z⁻¹ ∈ (movedRadical D.N w.rep).subgroupOf E.N :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact h)
  change MulAut.conj w.rep⁻¹ ((y : G) * (z : G)⁻¹) ∈ D.N at hzy
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  apply hN
  rw [MulAut.conj_apply, inv_inv] at hzy
  rw [show cell w y * (cell w z)⁻¹ = w.rep⁻¹ * ((y : G) * (z : G)⁻¹) * w.rep by
    unfold cell
    group]
  exact hzy

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem opposite_unique (Q B : Subgroup G)
    (he : IsOpenEmbedding (fun z : Q × B => (z.1 : G) * (z.2 : G)))
    (p : Q) (b b' : B) (h : quotientMap Q ((p : G) * (b : G)) = quotientMap Q b') :
    b = b' := by
  have hu : (b' : G) * ((p : G) * (b : G))⁻¹ ∈ Q :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact h)
  let u : Q := ⟨_, hu⟩
  have hm : ((u * p : Q) : G) * (b : G) = ((1 : Q) : G) * (b' : G) := by
    change ((b' : G) * ((p : G) * (b : G))⁻¹ * (p : G)) * (b : G) = 1 * (b' : G)
    group
  exact congrArg Prod.snd (he.injective (a₁ := (u * p, b)) (a₂ := (1, b')) hm)

omit [LocallyCompactSpace G] in
private theorem shrink_cell (Q B : Subgroup G) (hN : D.N ≤ Q)
    (he : IsOpenEmbedding (fun z : Q × B => (z.1 : G) * (z.2 : G)))
    (hr : ∀ y : E.N, ∃ z : E.N, (Quotient.mk _ z : w.domain) = Quotient.mk _ y ∧
      cell w z ∈ B) (U : Set E.N) (hU : IsOpen U) (h1 : (1 : E.N) ∈ U) :
    ∃ O : Set (LeftQuotient Q), IsOpen O ∧ quotientMap Q 1 ∈ O ∧
      ∀ y : E.N, quotientMap Q (cell w y) ∈ O →
        ∃ z : E.N, (Quotient.mk _ z : w.domain) = Quotient.mk _ y ∧ z ∈ U := by
  obtain ⟨V, hV, eV⟩ := isOpen_induced_iff.mp hU
  let A := {t : Q × B | w.rep * (t.2 : G) * w.rep⁻¹ ∈ V}
  have hA : IsOpen A := hV.preimage (show Continuous
    (fun t : Q × B => w.rep * (t.2 : G) * w.rep⁻¹) by fun_prop)
  let Z := (fun t : Q × B => (t.1 : G) * (t.2 : G)) '' A
  have hZ : IsOpen Z := he.isOpenMap A hA
  refine ⟨quotientMap Q '' Z, (QuotientIntegration.leftQuotient_isOpenQuotientMap Q).isOpenMap Z hZ,
    Set.mem_image_of_mem _ ?_, ?_⟩
  · refine ⟨(1, 1), ?_, by simp⟩
    have hV1 : (1 : G) ∈ V := show (1 : E.N) ∈ Subtype.val ⁻¹' V from eV.symm ▸ h1
    simpa [A] using hV1
  · rintro y ⟨_, ⟨⟨p, b⟩, hb, rfl⟩, hy⟩
    obtain ⟨z, hz, hzB⟩ := hr y
    have hbz := opposite_unique Q B he p b ⟨_, hzB⟩ (hy.trans (cell_class w hN hz).symm)
    refine ⟨z, hz, ?_⟩
    change w.rep * (b : G) * w.rep⁻¹ ∈ V at hb
    rw [hbz] at hb
    rw [← eV]
    change (z : G) ∈ V
    change w.rep * (w.rep⁻¹ * (z : G) * w.rep) * w.rep⁻¹ ∈ V at hb
    simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using hb

private theorem cutoff_cell (Q B : Subgroup G) (hN : D.N ≤ Q) (hQ : IsClosed (Q : Set G))
    (he : IsOpenEmbedding (fun z : Q × B => (z.1 : G) * (z.2 : G)))
    (hr : ∀ y : E.N, ∃ z : E.N, (Quotient.mk _ z : w.domain) = Quotient.mk _ y ∧
      cell w z ∈ B) [MeasurableSpace w.domain] (μ : Measure w.domain)
    [IsLocallyFiniteMeasure μ] (U : Set E.N) (hU : IsOpen U) (h1 : (1 : E.N) ∈ U) :
    ∃ C : Set (LeftQuotient Q), IsCompact C ∧ IsOpen C ∧
      ∃ S : Set w.domain, IsOpen S ∧ S.Nonempty ∧ μ S < ⊤ ∧
        (∀ y : E.N, quotientMap Q (cell w y) ∈ C → Quotient.mk _ y ∈ S) ∧
        ∀ x ∈ S, ∃ z ∈ U, (Quotient.mk _ z : w.domain) = x ∧ quotientMap Q (cell w z) ∈ C := by
  let q : E.N → w.domain := Quotient.mk _
  have hq : IsOpenQuotientMap q :=
    QuotientIntegration.leftQuotient_isOpenQuotientMap ((movedRadical D.N w.rep).subgroupOf E.N)
  obtain ⟨V, h1V, hV, hμ⟩ := (isCompact_singleton (x := q 1)).exists_open_superset_measure_lt_top μ
  obtain ⟨O, hO, h1O, hsmall⟩ := shrink_cell w Q B hN he hr (U ∩ q ⁻¹' V)
    (hU.inter (hV.preimage hq.continuous)) ⟨h1, h1V (Set.mem_singleton _)⟩
  obtain ⟨C, hc, ho, h1C, hCO⟩ :=
    exists_compactClopen_quotientNeighborhood Q hQ _ O hO h1O
  let T := {y : E.N | quotientMap Q (cell w y) ∈ C}
  have hT : IsOpen T := ho.isOpen.preimage
    ((QuotientIntegration.leftQuotient_isOpenQuotientMap Q).continuous.comp (cell_continuous w))
  have hs : ∀ x ∈ q '' T, ∃ z ∈ U ∩ q ⁻¹' V, q z = x ∧ quotientMap Q (cell w z) ∈ C := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzu⟩ := hsmall y (hCO hy)
    exact ⟨z, hzu, hz, (cell_class w hN hz).symm ▸ (show quotientMap Q (cell w y) ∈ C from hy)⟩
  refine ⟨C, hc, ho.isOpen, q '' T, hq.isOpenMap T hT, ⟨q 1, 1, ?_, rfl⟩, ?_,
    fun y hy => ⟨y, hy, rfl⟩, ?_⟩
  · change quotientMap Q (cell w 1) ∈ C
    rwa [cell_one]
  · refine lt_of_le_of_lt (measure_mono ?_) hμ
    intro x hx
    obtain ⟨z, hz, rfl, _⟩ := hs x hx
    exact hz.2
  · intro x hx
    obtain ⟨z, hz, hzx, hzc⟩ := hs x hx
    exact ⟨z, hz.1, hzx, hzc⟩

set_option maxHeartbeats 800000 in
/-- A coarse cutoff makes the integrand an indicator times a nonzero vector. -/
theorem selectedNonvanishing : SelectedNonvanishingStatement.{g,r,v} := by
  intro G _ _ _ _ D E w π hM _ _ μ _ _ J hJ Q B hN hQ he hr V _ _ σ j L hj heval c hc
  have hj' : ∃ f, j f ≠ 0 := by
    by_contra! h
    exact hj (Representation.IntertwiningMap.ext (LinearMap.ext h))
  obtain ⟨f, hf⟩ := hj'
  obtain ⟨x, hx⟩ := exists_smoothInduced_eval_ne_zero _ _ hf
  let f₀ := smoothInduced Q σ x f
  let a := D.eval π.representation (j f₀) 1
  have ha : a ≠ 0 := by
    have ht : j f₀ = D.ind π.representation x (j f) :=
      LinearMap.congr_fun (j.isIntertwining' x) f
    unfold a
    rw [ht]
    change D.eval π.representation (j f) (1 * x) ≠ 0
    rw [one_mul]
    exact hx
  let U := {y : E.N | D.eval π.representation (j f₀) (cell w y) = a}
  have hU : IsOpen U := ((eval_isLocallyConstant _ _ (j f₀)).isOpen_fiber a).preimage
    (cell_continuous w)
  have h1 : (1 : E.N) ∈ U := by
    change D.eval π.representation (j f₀) (cell w 1) = a
    rw [cell_one]
  obtain ⟨C, hC, ho, S, hS, hSne, hμ, hmem, hrep⟩ := cutoff_cell w Q B hN hQ he hr μ U hU h1
  let f₁ := smoothQuotientCutoff Q σ C hC ho f₀
  obtain ⟨F, hF, hi⟩ := hJ (j f₁) w.rep
  have hInd : F = S.indicator (fun _ => a) := by
    funext t
    by_cases ht : t ∈ S
    · obtain ⟨z, hz, rfl, hzc⟩ := hrep t ht
      rw [Set.indicator_of_mem ht, hF, heval]
      change L (eval Q σ (smoothQuotientCutoff Q σ C hC ho f₀) (cell w z)) = a
      rw [eval_smoothQuotientCutoff, ite_eq_left hzc, ← heval]
      exact hz
    · obtain ⟨y, rfl⟩ := Quotient.exists_rep t
      rw [Set.indicator_of_notMem ht, hF, heval]
      change L (eval Q σ (smoothQuotientCutoff Q σ C hC ho f₀) (cell w y)) = 0
      rw [eval_smoothQuotientCutoff, ite_eq_right (mt (hmem y) ht), map_zero]
  rw [hInd] at hi
  have hvalue := hi.unique (compactCofinal hM) π.property
    (hasIntegral_indicator_const π.representation μ hS.measurableSet hμ.ne a)
  have hm : ((μ S).toReal : ℂ) ≠ 0 := by
    exact_mod_cast (ENNReal.toReal_pos (hS.measure_pos μ hSne).ne' hμ.ne).ne'
  refine ⟨f₁, smul_ne_zero hc ?_⟩
  intro hzero
  rw [hzero] at hvalue
  exact smul_ne_zero hm ha hvalue.symm

end Langlands.Endoscopy.GenericIntertwining
