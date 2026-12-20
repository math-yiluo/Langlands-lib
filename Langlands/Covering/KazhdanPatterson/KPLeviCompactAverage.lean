import Langlands.Covering.KazhdanPatterson.KPLeviIntegratedCompact
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Nonzero compact averages from a product of locally compact groups -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson
open MeasureTheory MeasureTheory.Measure Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {M : Type} [Group M] [MeasurableSpace M] {ρ : Representation ℂ M E}
  {hn : ∀ g x, ‖ρ g x‖ = ‖x‖} {hm : ∀ x, StronglyMeasurable fun g => ρ g x}

/-- A sufficiently small average cannot kill a chosen nonzero vector. -/
theorem blockActionAverage.map_ne_zero {X : Type} [MeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] (hν : 0 < ν Set.univ)
    {q : X → M} (hq : Measurable q) {x : E} (hx : x ≠ 0)
    (he : ∀ᵐ t ∂ν, ‖ρ (q t) x - x‖ ≤ ‖x‖ / 2) :
    blockActionAverage ρ hn hm (ν.map q) ≠ 0 := by
  intro hz
  have hpos : 0 < ν.real Set.univ := ENNReal.toReal_pos hν.ne' (measure_ne_top _ _)
  have hle := norm_integral_le_of_norm_le_const he
  rw [integral_sub (blockActionAverage.integrable ρ hn hm ν hq x) (integrable_const x),
    ← blockActionAverage.map_apply ρ hn hm ν hq x, hz, zero_apply,
    zero_sub, norm_neg, integral_const, norm_smul, Real.norm_of_nonneg hpos.le] at hle
  rw [mul_comm] at hle
  exact (mul_lt_mul_of_pos_right (half_lt_self (norm_pos_iff.mpr hx)) hpos).not_ge hle

variable {J : Type} [Group J] {k : ℕ} {G D : Fin k → Type}
  [∀ i, Group (G i)] [∀ i, Group (D i)] [TopologicalSpace M]
  [TopologicalSpace J] [∀ i, TopologicalSpace (D i)]

/-- A quotient presentation of the group by independent block factors
and one auxiliary factor. Each block has exactly the prescribed image. -/
def IsBlockQuotient (j : ∀ i, G i →* M) (q : J × (∀ i, D i) →* M) : Prop :=
  Continuous q ∧ Function.Surjective q ∧
    ∀ i m, (∃ t : D i, q (1, Pi.mulSingle i t) = m) ↔ m ∈ (j i).range

namespace IsBlockQuotient
variable {j : ∀ i, G i →* M} {q : J × (∀ i, D i) →* M}

omit [MeasurableSpace M] in
theorem commute (h : IsBlockQuotient j q) (i) (a : J × (∀ i, D i)) (ha : a.2 i = 1)
    (g : G i) : Commute (q a) (j i g) := by
  obtain ⟨t,ht⟩ := (h.2.2 i _).mpr ⟨g,rfl⟩
  rw [← ht]
  apply Commute.map _ q
  change a * (1, Pi.mulSingle i t) = (1, Pi.mulSingle i t) * a
  ext l
  · simp
  · by_cases hil : l = i
    · subst l
      simp [ha]
    · simp [Pi.mulSingle_eq_of_ne hil]

variable [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
  [IsTopologicalGroup M] [BorelSpace M]
  [T2Space J] [LocallyCompactSpace J] [SecondCountableTopology J] [IsTopologicalGroup J]
  [∀ i, T2Space (D i)] [∀ i, LocallyCompactSpace (D i)]
  [∀ i, SecondCountableTopology (D i)] [∀ i, IsTopologicalGroup (D i)]

/-- Choose a small rectangular neighborhood of the identity. Its restricted
product Haar measure has positive mass and gives a compact average. -/
theorem compactBlockTest [Nontrivial E] (h : IsBlockQuotient j q)
    {μ : Measure M} [IsHaarMeasure μ] (hT : HasCompactIntegratedAction ρ hn hm μ)
    (hρ : ∀ x, Continuous fun g => ρ g x) : HasCompactBlockTest (fun i => ρ.comp (j i)) := by
  let : MeasurableSpace J := borel _
  let : BorelSpace J := ⟨rfl⟩
  let : ∀ i, MeasurableSpace (D i) := fun _ => borel _
  let : ∀ i, BorelSpace (D i) := fun _ => ⟨rfl⟩
  let ν : Measure J := haar
  let δ : ∀ i, Measure (D i) := fun _ => haar
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  have he : {t : J × (∀ i, D i) | ‖ρ (q t) x - x‖ < ‖x‖ / 2} ∈ 𝓝 (1, 1) := by
    refine (isOpen_lt (((hρ x).comp h.1).sub continuous_const |>.norm)
      continuous_const).mem_nhds ?_
    change ‖ρ (q 1) x - x‖ < ‖x‖ / 2
    simpa using half_pos (norm_pos_iff.mpr hx)
  obtain ⟨U,hU,W,hW,hUW⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨A,hA,hAU,hAc⟩ := LocallyCompactSpace.local_compact_nhds _ U hU
  rw [nhds_pi, Filter.mem_pi] at hW
  obtain ⟨I, -, V, hV, hVW⟩ := hW
  choose B hB hBV hBc using fun i => LocallyCompactSpace.local_compact_nhds _ _ (hV i)
  let R := A ×ˢ (Set.univ.pi B)
  have hR : R ∈ 𝓝 (1 : J × (∀ i, D i)) :=
    mem_nhds_prod_iff.mpr ⟨A,hA,_,(set_pi_mem_nhds_iff Set.finite_univ _).mpr
      (fun i _ => hB i),Set.Subset.rfl⟩
  have hRm : MeasurableSet R := hAc.measurableSet.prod (MeasurableSet.univ_pi
    fun i => (hBc i).measurableSet)
  have hsub : R ⊆ {t | ‖ρ (q t) x - x‖ < ‖x‖ / 2} := fun t ht =>
    hUW ⟨hAU ht.1,hVW (fun i _ => hBV i (ht.2 i trivial))⟩
  let σ := ν.prod (Measure.pi δ)
  let η := (ν.restrict A).prod (Measure.pi fun i => (δ i).restrict (B i))
  have hη : η = σ.restrict R := by
    unfold η σ R
    rw [← Measure.restrict_pi_pi, Measure.prod_restrict]
  have : IsFiniteMeasure (ν.restrict A) := isFiniteMeasure_restrict.mpr hAc.measure_lt_top.ne
  have : ∀ i, IsFiniteMeasure ((δ i).restrict (B i)) := fun i =>
    isFiniteMeasure_restrict.mpr (hBc i).measure_lt_top.ne
  have hq : Measurable q := h.1.measurable
  have hc : IsCompactOperator (blockActionAverage ρ hn hm (η.map q)) :=
    hT.map_average (NeZero.ne _) σ (hη.le.trans restrict_le_self) q hq h.2.1
  have hp : 0 < η Set.univ := by
    rw [hη, Measure.restrict_apply_univ]
    exact σ.measure_pos_of_mem_nhds hR
  have hz : blockActionAverage ρ hn hm (η.map q) ≠ 0 := by
    apply blockActionAverage.map_ne_zero hp hq hx
    rw [hη]
    exact (ae_restrict_mem hRm).mono fun t ht => (show _ < _ from hsub ht).le
  let α := q.comp (MonoidHom.inr J (∀ i, D i))
  have hα : Measurable α := hq.comp (measurable_const.prodMk measurable_id)
  refine blockActionAverage.compactBlockTest ρ hn hm (ν.restrict A)
    (fun i => (δ i).restrict (B i)) α hα j (fun i t => (h.2.2 i _).mp ⟨t,rfl⟩)
    (fun i a ha => h.commute i (1,a) ha) ?_ (p := fun a => q (a,1))
    (hq.comp (measurable_id.prodMk measurable_const)) (fun i t => h.commute i (t,1) rfl)
    hq ?_ hc hz
  · intro i l hil g y
    obtain ⟨t,ht⟩ := (h.2.2 i _).mpr ⟨g,rfl⟩
    rw [← ht]
    exact h.commute l _ (Pi.mulSingle_eq_of_ne hil.symm _) y
  · intro a b
    change q (a,b) = q (a,1) * q (1,b)
    simp [← map_mul]

end IsBlockQuotient
end Langlands.KazhdanPatterson
