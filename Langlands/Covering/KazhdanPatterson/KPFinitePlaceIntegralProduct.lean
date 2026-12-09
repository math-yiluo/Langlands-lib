import Langlands.Covering.KazhdanPatterson.KPAdelePlaceHaarSplitting

/-! # Extracting a finite set of local integrals from an adelic integral -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.KTheory
open Langlands.Global (Adeles FinitePlace)

namespace Langlands.KazhdanPatterson

universe u v

variable {K : Type u} [Field K] [NumberField K] {I : Type v}

local notation "F" => placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)

/-- The family of components at one place of a family of adeles. -/
def kpAdeleCoordinatesAt (q : NumberFieldPlace K) (Y : I → Adeles K) : I → F q :=
  fun i => kpAdeleEval q (Y i)

/-- The unit test function on the family of coordinates at a finite place. -/
def kpIntegralPlaceCoordinateIndicator (q : FinitePlace K) : (I → F (.inl q)) → ℂ :=
  (Set.univ.pi fun _ : I => (O (.inl q) : Set (F (.inl q)))).indicator 1

variable (K I) [Fintype I] in
/-- Splitting off the local factors at a finite set of finite places leaves an
adelic integral with the unit test function at those places. The adelic factor
is invariant under translations supported in the finite set. -/
def KPFinitePlaceIntegralProductStatement : Prop :=
  letI : MeasurableSpace (Adeles K) := borel _
  letI : ∀ q : FinitePlace K, MeasurableSpace (F (.inl q)) := fun _ => borel _
  ∀ (μ : Measure (Adeles K)), μ.IsAddHaarMeasure →
  ∀ (μq : ∀ q : FinitePlace K, Measure (F (.inl q))),
    (∀ q, IsKPPlaceHaar (.inl q) (μq q)) →
  ∀ (T : Finset (FinitePlace K)) (G : (I → Adeles K) → ℂ),
    (∀ q ∈ T, ∀ (Y : I → Adeles K) (b : I → F (.inl q)),
      G (Y + fun i => kpAdeleSingle (.inl q) (b i)) = G Y) →
  ∀ h : ∀ q : FinitePlace K, (I → F (.inl q)) → ℂ,
    (∫ Y, G Y * ∏ q ∈ T, h q (kpAdeleCoordinatesAt (.inl q) Y) ∂(Measure.pi fun _ => μ)) =
      (∫ Y, G Y * ∏ q ∈ T, kpIntegralPlaceCoordinateIndicator q
        (kpAdeleCoordinatesAt (.inl q) Y) ∂(Measure.pi fun _ => μ)) *
      ∏ q ∈ T, ∫ b, h q b ∂(Measure.pi fun _ => μq q)

/-- Translation supported at a place leaves all other coordinates unchanged. -/
theorem kpAdeleCoordinatesAt_add_single_of_ne {p q : NumberFieldPlace K} (hpq : p ≠ q)
    (Y : I → Adeles K) (b : I → F p) :
    kpAdeleCoordinatesAt q (Y + fun i => kpAdeleSingle p (b i)) = kpAdeleCoordinatesAt q Y := by
  classical
  funext i
  simp [kpAdeleCoordinatesAt, kpAdeleEval_kpAdeleSingle, Pi.single_eq_of_ne hpq.symm]

theorem kpFinitePlaceIntegralProduct [Fintype I] : KPFinitePlaceIntegralProductStatement K I := by
  classical
  let : MeasurableSpace (Adeles K) := borel _
  let : ∀ q : FinitePlace K, MeasurableSpace (F (.inl q)) := fun _ => borel _
  intro μ hμ μq hμq T G hG h
  induction T using Finset.induction_on generalizing G with
  | empty => simp
  | @insert q T hq ih =>
    let G₁ : (I → Adeles K) → ℂ := fun Y => G Y * ∏ p ∈ T, h p (kpAdeleCoordinatesAt (.inl p) Y)
    let G₂ : (I → Adeles K) → ℂ := fun Y =>
      G Y * kpIntegralPlaceCoordinateIndicator q (kpAdeleCoordinatesAt (.inl q) Y)
    have hG₁ (Y : I → Adeles K) (b : I → F (.inl q)) :
        G₁ (Y + fun i => kpAdeleSingle (.inl q) (b i)) = G₁ Y := by
      dsimp only [G₁]
      rw [hG q (Finset.mem_insert_self q T)]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [kpAdeleCoordinatesAt_add_single_of_ne (Sum.inl_injective.ne (ne_of_mem_of_not_mem hp hq).symm)]
    have hG₂ (p : FinitePlace K) (hp : p ∈ T) (Y : I → Adeles K) (b : I → F (.inl p)) :
        G₂ (Y + fun i => kpAdeleSingle (.inl p) (b i)) = G₂ Y := by
      dsimp only [G₂]
      rw [hG p (Finset.mem_insert_of_mem hp),
        kpAdeleCoordinatesAt_add_single_of_ne (Sum.inl_injective.ne (ne_of_mem_of_not_mem hp hq))]
    have hsplit := integral_mul_kpAdeleEval_eq q μ hμ (μq q) (hμq q) G₁ hG₁ (h q)
    change (∫ Y, G₁ Y * h q (kpAdeleCoordinatesAt (.inl q) Y) ∂(Measure.pi fun _ => μ)) =
      (∫ Y, G₁ Y * kpIntegralPlaceCoordinateIndicator q (kpAdeleCoordinatesAt (.inl q) Y)
        ∂(Measure.pi fun _ => μ)) * _ at hsplit
    have hcomm (Y : I → Adeles K) :
        G₁ Y * kpIntegralPlaceCoordinateIndicator q (kpAdeleCoordinatesAt (.inl q) Y) =
        G₂ Y * ∏ p ∈ T, h p (kpAdeleCoordinatesAt (.inl p) Y) := by
      dsimp only [G₁, G₂]
      ac_rfl
    simp_rw [hcomm] at hsplit
    rw [ih G₂ hG₂] at hsplit
    simp only [Finset.prod_insert hq, ← mul_assoc]
    simp only [G₁, G₂] at hsplit
    simpa only [mul_right_comm] using hsplit

end Langlands.KazhdanPatterson
