import Langlands.Covering.KazhdanPatterson.KPFinitePlaceIntegralProduct
import Langlands.Covering.KazhdanPatterson.KPStarSectionSelmerSupport
import Langlands.Global.AdelicCoordinateExhaustion

/-! # The finite-place tail product of an adelic integral -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.KTheory
open Langlands.Global (Adeles FinitePlace)
open Langlands.Global.AdelicCoordinateExhaustion

namespace Langlands.KazhdanPatterson

universe u v

variable {K : Type u} [Field K] [NumberField K] {I : Type v}

local notation "F" => placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)

/-- The integrality condition on the exhaustion sets in the coordinates of the cover. -/
theorem mem_integralOutside_iff_kpAdeleCoordinatesAt (A : Finset (FinitePlace K))
    (Y : I → Adeles K) :
    Y ∈ integralOutside I A ↔ ∀ q ∉ A, ∀ i, kpAdeleCoordinatesAt (.inl q) Y i ∈ O (.inl q) := by
  simp only [mem_integralOutside_iff, kpAdeleCoordinatesAt, kpAdeleEval_inl_mem_iff]
  rfl

variable (K I) [Fintype I] in
/-- The integral of an integrable joint factor times local factors away from
`S` equals the integral on the families integral outside `S` times the
convergent product of the away local integrals. The joint factor is invariant
under translation at the places away from `S`, and each local factor equals one
on integral coordinates. -/
def KPAdelicTailIntegralProductStatement : Prop :=
  letI : MeasurableSpace (Adeles K) := borel _
  letI : ∀ q : FinitePlace K, MeasurableSpace (F (.inl q)) := fun _ => borel _
  ∀ (μ : Measure (Adeles K)), μ.IsAddHaarMeasure →
  ∀ (μq : ∀ q : FinitePlace K, Measure (F (.inl q))),
    (∀ q, IsKPPlaceHaar (.inl q) (μq q)) →
  ∀ (S : Finset (FinitePlace K)) (G : (I → Adeles K) → ℂ),
    (∀ q ∉ S, ∀ (Y : I → Adeles K) (b : I → F (.inl q)),
      G (Y + fun i => kpAdeleSingle (.inl q) (b i)) = G Y) →
  ∀ h : ∀ q : FinitePlace K, (I → F (.inl q)) → ℂ,
    (∀ q ∉ S, ∀ b : I → F (.inl q), (∀ i, b i ∈ O (.inl q)) → h q b = 1) →
    let μI := Measure.pi fun _ : I => μ
    let f : (I → Adeles K) → ℂ := fun Y =>
      G Y * ∏ᶠ q : {q : FinitePlace K // q ∉ S}, h q.1 (kpAdeleCoordinatesAt (.inl q.1) Y)
    Integrable f μI → ∀ R : ℂ,
    HasProd (fun q : {q : FinitePlace K // q ∉ S} =>
      ∫ b, h q.1 b ∂(Measure.pi fun _ : I => μq q.1)) R →
    (∫ Y, f Y ∂μI) = R * ∫ Y in integralOutside I S, G Y ∂μI

theorem kpAdelicTailIntegralProduct [Fintype I] : KPAdelicTailIntegralProductStatement K I := by
  classical
  let : MeasurableSpace (Adeles K) := borel _
  let : ∀ q : FinitePlace K, MeasurableSpace (F (.inl q)) := fun _ => borel _
  intro μ hμ μq hμq S G hG h hunit μI f hf R hprod
  let localIntegral (q : FinitePlace K) := ∫ b, h q b ∂(Measure.pi fun _ : I => μq q)
  have hfin (A : Finset (FinitePlace K)) {Y : I → Adeles K} (hY : Y ∈ integralOutside I A) :
      (∏ᶠ q : {q : FinitePlace K // q ∉ S}, h q.1 (kpAdeleCoordinatesAt (.inl q.1) Y)) =
        ∏ q ∈ A \ S, h q (kpAdeleCoordinatesAt (.inl q) Y) := by
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := (A \ S).subtype fun q => q ∉ S)]
    · exact Finset.prod_subtype_of_mem (fun q => h q (kpAdeleCoordinatesAt (.inl q) Y))
        (fun q hq => (Finset.mem_sdiff.mp hq).2)
    · intro q hq
      have hqA : q.1 ∈ A := by
        by_contra hn
        exact hq (hunit q.1 q.2 _ ((mem_integralOutside_iff_kpAdeleCoordinatesAt _ _).mp hY _ hn))
      simp [hqA, q.2]
  have htrunc (A : Finset (FinitePlace K)) (hSA : S ⊆ A) :
      (∫ Y in integralOutside I A, f Y ∂μI) =
        (∫ Y in integralOutside I S, G Y ∂μI) * ∏ q ∈ A \ S, localIntegral q := by
    let G' := (integralOutside I A).indicator G
    have hinv (q : FinitePlace K) (hq : q ∈ A \ S) (Y : I → Adeles K) (b : I → F (.inl q)) :
        G' (Y + fun i => kpAdeleSingle (.inl q) (b i)) = G' Y := by
      have hqA := (Finset.mem_sdiff.mp hq).1
      have hmem : (Y + fun i => kpAdeleSingle (.inl q) (b i)) ∈ integralOutside I A ↔
          Y ∈ integralOutside I A := by
        simp only [mem_integralOutside_iff_kpAdeleCoordinatesAt]
        refine forall_congr' fun p => forall_congr' fun hp => ?_
        rw [kpAdeleCoordinatesAt_add_single_of_ne (Sum.inl_injective.ne (ne_of_mem_of_not_mem hqA hp))]
      simp only [G', Set.indicator, hmem, hG q (Finset.mem_sdiff.mp hq).2 Y b]
    have hleft : (∫ Y in integralOutside I A, f Y ∂μI) =
        ∫ Y, G' Y * ∏ q ∈ A \ S, h q (kpAdeleCoordinatesAt (.inl q) Y) ∂μI := by
      rw [← integral_indicator (measurableSet_integralOutside A)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
      change (integralOutside I A).indicator f Y =
        G' Y * ∏ q ∈ A \ S, h q (kpAdeleCoordinatesAt (.inl q) Y)
      by_cases hY : Y ∈ integralOutside I A
      · rw [Set.indicator_of_mem hY, show G' Y = G Y from Set.indicator_of_mem hY G]
        exact congrArg (G Y * ·) (hfin A hY)
      · rw [Set.indicator_of_notMem hY, show G' Y = 0 from Set.indicator_of_notMem hY G, zero_mul]
    have hright :
        (∫ Y, G' Y * ∏ q ∈ A \ S, kpIntegralPlaceCoordinateIndicator q
          (kpAdeleCoordinatesAt (.inl q) Y) ∂μI) = ∫ Y in integralOutside I S, G Y ∂μI := by
      rw [← integral_indicator (measurableSet_integralOutside S)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
      change G' Y * (∏ q ∈ A \ S, kpIntegralPlaceCoordinateIndicator q
        (kpAdeleCoordinatesAt (.inl q) Y)) = (integralOutside I S).indicator G Y
      by_cases hYS : Y ∈ integralOutside I S
      · have hYA := integralOutside_mono hSA hYS
        rw [Set.indicator_of_mem hYS, show G' Y = G Y from Set.indicator_of_mem hYA G]
        rw [Finset.prod_eq_one, mul_one]
        intro q hq
        exact Set.indicator_of_mem (Set.mem_univ_pi.mpr
          ((mem_integralOutside_iff_kpAdeleCoordinatesAt _ _).mp hYS q (Finset.mem_sdiff.mp hq).2)) _
      · rw [Set.indicator_of_notMem hYS]
        by_cases hYA : Y ∈ integralOutside I A
        · obtain ⟨q, hq, hn⟩ : ∃ q ∈ A \ S, ¬ ∀ i, kpAdeleCoordinatesAt (.inl q) Y i ∈ O (.inl q) := by
            by_contra! hAll
            exact hYS ((mem_integralOutside_iff_kpAdeleCoordinatesAt _ _).mpr fun q hq =>
              if hqA : q ∈ A then hAll q (Finset.mem_sdiff.mpr ⟨hqA, hq⟩) else
                (mem_integralOutside_iff_kpAdeleCoordinatesAt _ _).mp hYA q hqA)
          have hz : kpIntegralPlaceCoordinateIndicator q (kpAdeleCoordinatesAt (.inl q) Y) = 0 :=
            Set.indicator_of_notMem (mt Set.mem_univ_pi.mp hn) (1 : (I → F (.inl q)) → ℂ)
          rw [Finset.prod_eq_zero hq hz, mul_zero]
        · rw [show G' Y = 0 from Set.indicator_of_notMem hYA G, zero_mul]
    rw [hleft, kpFinitePlaceIntegralProduct (K := K) (I := I) μ hμ μq hμq (A \ S) G' hinv h, hright]
  have hbase : (∫ Y in integralOutside I S, f Y ∂μI) = ∫ Y in integralOutside I S, G Y ∂μI := by
    simpa using htrunc S (Finset.Subset.refl S)
  rw [← hbase]
  refine integral_eq_hasProd_mul_setIntegral μI S hf hprod ?_
  intro A hSA q hq
  rw [htrunc A hSA, htrunc (Finset.cons q.1 A hq) (Finset.Subset.trans hSA (Finset.subset_cons _))]
  rw [Finset.cons_eq_insert, Finset.insert_sdiff_of_notMem _ q.2,
    Finset.prod_insert (fun h => hq (Finset.mem_sdiff.mp h).1)]
  change _ = localIntegral q.1 * _
  ac_rfl

end Langlands.KazhdanPatterson
