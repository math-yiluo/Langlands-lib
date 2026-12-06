import Langlands.Covering.AdeleCovolumeDomain
import Langlands.Covering.GenuineBorelUnipotentSplitting
import Langlands.Group.GL.UnitriangularEntryPattern

/-! # Product fundamental domains for adelic upper unitriangular pattern groups -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open MeasureTheory Topology Langlands.Global Langlands.GeneralLinear NumberField

universe u

private theorem existsUnique_triangular_fixed {I T : Type*} [Inhabited T]
    (gap : I → ℕ) {d : ℕ} (hgap : ∀ i, gap i < d) (F : (I → T) → I → T)
    (htri : ∀ (i : I) (x y : I → T), (∀ j, gap j < gap i → x j = y j) → F x i = F y i) :
    ∃! x, F x = x := by
  have h (m : ℕ) (x y : I → T) (i : I) (hi : gap i < m) : (F^[m] x) i = (F^[m] y) i := by
    induction m generalizing i with
    | zero => omega
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact htri i _ _ fun j hj => ih j (by omega)
  have heq (x y : I → T) : F^[d] x = F^[d] y := funext fun i => h d x y i (hgap i)
  let x : I → T := fun _ => default
  refine ⟨F^[d] x, ?_, ?_⟩
  · change F (F^[d] x) = F^[d] x
    rw [← Function.iterate_succ_apply' F d x, Function.iterate_succ_apply]
    exact heq _ _
  · intro y hy
    rw [← Function.iterate_fixed hy d]
    exact heq _ _

variable (K : Type u) [Field K] [NumberField K] {r : ℕ}
  (P : Fin r → Fin r → Prop) (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j) [DecidableRel P]

local notation "Nrat" => unitriangularPattern (R := K) P hP
local notation "Nadel" => unitriangularPattern (R := Adeles K) P hP
local notation "Entry" => UnitriangularPatternEntry P

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
private local instance : MeasurableSpace (Nadel) := borel _
private local instance : BorelSpace (Nadel) := ⟨rfl⟩

/-- Diagonal rational embedding for a fixed entry pattern. -/
def rationalPatternHom : Nrat →* Nadel :=
  (rationalUpperUnipotent.comp (Nrat).subtype).codRestrict _ (fun g ij hij => by
    change Langlands.Global.diagonal K (unitriangularEntryEquiv g.val ij) = 0
    rw [g.property ij hij, map_zero])

omit [DecidableRel P] in
@[simp] theorem rationalPatternHom_entry (g : Nrat) (ij : UpperEntryPair r) :
    unitriangularEntryEquiv (rationalPatternHom K P hP g).val ij =
      Langlands.Global.diagonal K (unitriangularEntryEquiv g.val ij) := rfl

omit [DecidableRel P] in
theorem rationalPatternHom_injective : Function.Injective (rationalPatternHom K P hP) := by
  intro a b h
  apply Subtype.ext
  apply unitriangularEntryEquiv.injective
  funext ij
  apply NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers K) K
  exact congrArg (fun x : Nadel => unitriangularEntryEquiv x.val ij) h

/-- The box of upper entries lying in the scalar adelic domain. -/
def patternAdeleDomain : Set (Nadel) :=
  (unitriangularPatternHomeomorph (R := Adeles K) P hP) ⁻¹'
    Set.pi Set.univ (fun _ => adeleCovolumeDomain K)

theorem measurableSet_patternAdeleDomain : MeasurableSet (patternAdeleDomain K P hP) :=
  (unitriangularPatternHomeomorph (R := Adeles K) P hP).measurable
    (MeasurableSet.univ_pi fun _ => measurableSet_adeleCovolumeDomain K)

theorem patternAdeleDomain_subset_compact :
    ∃ C : Set (Nadel), IsCompact C ∧ patternAdeleDomain K P hP ⊆ C := by
  let e := unitriangularPatternHomeomorph (R := Adeles K) P hP
  let B : Set (Entry → Adeles K) := Set.pi Set.univ (fun _ => closure (adeleCovolumeDomain K))
  refine ⟨e.symm '' B, (isCompact_univ_pi fun _ => isCompact_closure_adeleCovolumeDomain K).image
    e.symm.continuous, ?_⟩
  intro x hx
  exact ⟨e x, fun j hj => subset_closure (hx j hj), e.symm_apply_apply x⟩

private theorem existsUnique_diagonal_add_mem (a : Adeles K) :
    ∃! c : K, Langlands.Global.diagonal K c + a ∈ adeleCovolumeDomain K := by
  obtain ⟨⟨b, c, rfl⟩, h, huniq⟩ := existsUnique_add_mem_adeleCovolumeDomain K a
  refine ⟨c, h, fun c' hc' => ?_⟩
  apply NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers K) K
  exact congrArg Subtype.val (huniq ⟨_, ⟨c', rfl⟩⟩ hc')

/-- Each adelic pattern matrix has a unique rational left translate in the entry box. -/
theorem existsUnique_rationalPattern_mul_mem (a : Nadel) :
    ∃! q : Nrat, rationalPatternHom K P hP q * a ∈ patternAdeleDomain K P hP := by
  let e := unitriangularPatternEquiv (R := K) P hP
  let pick (z : Adeles K) := (existsUnique_diagonal_add_mem K z).choose
  let bias (X : Entry → K) (ij : Entry) : Adeles K :=
    unitriangularEntryEquiv a.val ij.val +
      ∑ k : {k : Fin r // ij.1.1.1 < k ∧ k < ij.1.1.2},
        Langlands.Global.diagonal K (unitriangularPatternExtension P X
            ⟨(ij.val.val.1, k), k.2.1⟩) *
          unitriangularEntryEquiv a.val ⟨(k, ij.val.val.2), k.2.2⟩
  let F (X : Entry → K) (ij : Entry) : K := pick (bias X ij)
  have htri (ij : Entry) (x y : Entry → K)
      (h : ∀ j : Entry, unitriangularEntryGap j.val < unitriangularEntryGap ij.val → x j = y j) :
      F x ij = F y ij := by
    apply congrArg pick
    unfold bias
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : P ij.val.val.1 k.val
    · have hxy := h ⟨⟨(ij.val.val.1, k), k.2.1⟩, hk⟩ (unitriangularEntryGap_left ij.val k.2.1 k.2.2)
      simp only [unitriangularPatternExtension, dite_eq_left hk, hxy]
    · simp only [unitriangularPatternExtension, dite_eq_right hk]
  have hgap (ij : Entry) : unitriangularEntryGap ij.val < r :=
    lt_of_le_of_lt (Nat.sub_le _ _) ij.val.val.2.isLt
  have hchar (q : Nrat) : rationalPatternHom K P hP q * a ∈ patternAdeleDomain K P hP ↔
      F (e q) = e q := by
    change (∀ ij : Entry, ij ∈ Set.univ →
        unitriangularEntryEquiv ((rationalPatternHom K P hP q).val * a.val) ij.val ∈
          adeleCovolumeDomain K) ↔ _
    simp only [Set.mem_univ, true_implies, unitriangularEntryEquiv_mul, rationalPatternHom_entry]
    have he (ij : UpperEntryPair r) : unitriangularPatternExtension P (e q) ij =
        unitriangularEntryEquiv q.val ij := by
      calc
        _ = unitriangularEntryEquiv (e.symm (e q)).val ij :=
          (unitriangularPatternEquiv_symm_entry P hP (e q) ij).symm
        _ = _ := congrArg (fun q' => unitriangularEntryEquiv q'.val ij) (e.symm_apply_apply q)
    simp only [show ∀ ij : Entry, unitriangularEntryEquiv q.val ij.val = e q ij from fun _ => rfl]
    constructor
    · intro h
      funext ij
      have hx : Langlands.Global.diagonal K (e q ij) + bias (e q) ij ∈ adeleCovolumeDomain K := by
        simpa only [bias, he, add_assoc] using h ij
      exact ((existsUnique_diagonal_add_mem K (bias (e q) ij)).choose_spec.2 _ hx).symm
    · intro h ij
      have hh : pick (bias (e q) ij) = e q ij := congrFun h ij
      have hx := (existsUnique_diagonal_add_mem K (bias (e q) ij)).choose_spec.1
      change Langlands.Global.diagonal K (pick (bias (e q) ij)) + bias (e q) ij ∈ _ at hx
      rw [hh] at hx
      simpa only [bias, he, add_assoc] using hx
  let : Inhabited K := ⟨0⟩
  obtain ⟨X, hX, hu⟩ := existsUnique_triangular_fixed
    (fun ij : Entry => unitriangularEntryGap ij.val) hgap F htri
  refine ⟨e.symm X, (hchar _).2 ?_, fun q hq => e.injective ?_⟩
  · rwa [e.apply_symm_apply]
  · rw [e.apply_symm_apply]
    exact hu _ ((hchar _).1 hq)

/-- The rational subgroup of an adelic pattern group. -/
abbrev rationalPatternSubgroup : Subgroup (Nadel) := (rationalPatternHom K P hP).range

theorem countable_rationalPatternSubgroup : Countable (rationalPatternSubgroup K P hP) := by
  have : Countable K := numberField_countable K
  have hc : Countable (Nrat) := (unitriangularPatternEquiv (R := K) P hP).injective.countable
  exact (Set.countable_range (rationalPatternHom K P hP)).to_subtype

/-- The strict translates also define a measurable fundamental domain for the rational subgroup. -/
theorem isFundamentalDomain_patternAdeleDomain (μ : Measure (Nadel)) :
    IsFundamentalDomain (rationalPatternSubgroup K P hP) (patternAdeleDomain K P hP) μ := by
  apply IsFundamentalDomain.mk' (measurableSet_patternAdeleDomain K P hP).nullMeasurableSet
  intro a
  obtain ⟨q, hq, hu⟩ := existsUnique_rationalPattern_mul_mem K P hP a
  refine ⟨⟨_, ⟨q, rfl⟩⟩, hq, ?_⟩
  rintro ⟨_, q', rfl⟩ hq'
  exact Subtype.ext (congrArg (rationalPatternHom K P hP) (hu q' hq'))

/-- Product of copies of a scalar adelic measure in the allowed entries. -/
def patternAdeleMeasure (μ : Measure (Adeles K)) : Measure (Nadel) :=
  (Measure.pi fun _ : Entry => μ).map
    (unitriangularPatternHomeomorph (R := Adeles K) P hP).symm

/-- The entry chart identifies the restriction to the domain with the product of the scalar
restrictions. -/
theorem map_patternAdeleDomain (μ : Measure (Adeles K)) [SigmaFinite μ] :
    (Measure.pi fun _ : Entry => μ.restrict (adeleCovolumeDomain K)).map
        (unitriangularPatternHomeomorph (R := Adeles K) P hP).symm =
      (patternAdeleMeasure K P hP μ).restrict (patternAdeleDomain K P hP) := by
  let e := unitriangularPatternHomeomorph (R := Adeles K) P hP
  rw [← Measure.restrict_pi_pi,
    show Set.pi Set.univ (fun _ : Entry => adeleCovolumeDomain K) =
      e.symm ⁻¹' patternAdeleDomain K P hP by simp [e, patternAdeleDomain, Set.preimage_preimage]]
  exact (Measure.restrict_map e.symm.measurable (measurableSet_patternAdeleDomain K P hP)).symm

/-- The entry product is invariant under left translations in the pattern group. -/
theorem patternAdeleMeasure_isMulLeftInvariant (μ : Measure (Adeles K)) [SigmaFinite μ]
    [μ.IsAddLeftInvariant] : (patternAdeleMeasure K P hP μ).IsMulLeftInvariant := by
  let e := unitriangularPatternHomeomorph (R := Adeles K) P hP
  let ν := Measure.pi (fun _ : Entry => μ)
  constructor
  intro a
  have hp := measurePreserving_unitriangularPattern_left P hP μ a
  have hT : Measurable (fun x : Nadel => a * x) :=
    (continuous_const.mul continuous_id).measurable
  change (ν.map e.symm).map (a * ·) = ν.map e.symm
  have he : (a * ·) ∘ e.symm = e.symm ∘ (fun X => e (a * e.symm X)) := by
    funext X
    simp
  rw [Measure.map_map hT e.symm.measurable, he,
    ← Measure.map_map e.symm.measurable hp.measurable, hp.map_eq]

/-- The entry product is invariant under right translations in the pattern group. -/
theorem patternAdeleMeasure_isMulRightInvariant (μ : Measure (Adeles K)) [SigmaFinite μ]
    [μ.IsAddLeftInvariant] : (patternAdeleMeasure K P hP μ).IsMulRightInvariant := by
  let e := unitriangularPatternHomeomorph (R := Adeles K) P hP
  let ν := Measure.pi (fun _ : Entry => μ)
  constructor
  intro a
  have hp := measurePreserving_unitriangularPattern_right P hP μ a
  have hT : Measurable (fun x : Nadel => x * a) :=
    (continuous_id.mul continuous_const).measurable
  change (ν.map e.symm).map (· * a) = ν.map e.symm
  have he : (· * a) ∘ e.symm = e.symm ∘ (fun X => e (e.symm X * a)) := by
    funext X
    simp
  rw [Measure.map_map hT e.symm.measurable, he,
    ← Measure.map_map e.symm.measurable hp.measurable, hp.map_eq]

/-- Each pattern domain has volume one for the covolume-one entry measure. -/
theorem patternAdeleMeasure_domain (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ) :
    patternAdeleMeasure K P hP μ (patternAdeleDomain K P hP) = 1 := by
  have := hμ.1
  let e := unitriangularPatternHomeomorph (R := Adeles K) P hP
  have hpre : e.symm ⁻¹' patternAdeleDomain K P hP =
      Set.pi Set.univ (fun _ : Entry => adeleCovolumeDomain K) := by
    simp [e, patternAdeleDomain, Set.preimage_preimage]
  rw [patternAdeleMeasure, Measure.map_apply e.symm.measurable
    (measurableSet_patternAdeleDomain K P hP), hpre, Measure.pi_pi]
  simp [measure_adeleCovolumeDomain K hμ]

end Langlands.Covering.GenuineAutomorphic
