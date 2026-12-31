import Langlands.Stabilization.Global.HeckePureTensors

/-! # Product coordinates for the outside fixed space -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open MeasureTheory
open Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.Stabilization.Global

universe z t

section Basis

variable {V : Type z} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem extend_orthonormal [CompleteSpace V] {I : Type t}
    (w : I → V) (hw : Orthonormal ℂ w) :
    ∃ (J : Type z) (b : HilbertBasis (I ⊕ J) ℂ V), ∀ i, b (.inl i) = w i := by
  obtain ⟨s, e, hs, he⟩ := hw.toSubtypeRange.exists_hilbertBasis_extension
  let a : I → s := fun i => ⟨w i, hs (Set.mem_range_self _)⟩
  have ha : Function.Injective a := fun _ _ h => hw.linearIndependent.injective (congrArg Subtype.val h)
  let J := {x : s // x ∉ Set.range a}
  let r : I ⊕ J ≃ s := (Equiv.sumCongr (Equiv.ofInjective a ha) (Equiv.refl J)).trans
    (Equiv.sumCompl (· ∈ Set.range a))
  have hd : ⊤ ≤ (Submodule.span ℂ (Set.range (e ∘ r))).topologicalClosure := by
    rw [r.surjective.range_comp, e.dense_span]
  refine ⟨J, HilbertBasis.mk (e.orthonormal.comp r r.injective) hd, fun i => ?_⟩
  rw [HilbertBasis.coe_mk, he]
  rfl

private lemma vanish_on_span {I : Type*} (w : I → V) (φ : V →L[ℂ] ℂ)
    (h : ∀ i, φ (w i) = 0) {x : V} (hx : x ∈ (Submodule.span ℂ (Set.range w)).topologicalClosure) :
    φ x = 0 := by
  have hle : (Submodule.span ℂ (Set.range w)).topologicalClosure ≤ φ.ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) φ.isClosed_ker
    rintro _ ⟨i,rfl⟩
    exact h i
  exact hle hx

variable {S : Type} [Fintype S] {W : S → Type t} [∀ v, NormedAddCommGroup (W v)]
  [∀ v, InnerProductSpace ℂ (W v)] {I : S → Type t}
  (B : ∀ v, HilbertBasis (I v) ℂ (W v)) (T : ContinuousMultilinearMap ℂ W V)

private theorem tensor_orthonormal
    (hp : ∀ a b, inner ℂ (T a) (T b) = ∏ v, inner ℂ (a v) (b v)) :
    Orthonormal ℂ (fun j : ∀ v, I v => T fun v => B v (j v)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [hp]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact Finset.prod_eq_one fun v _ => by rw [orthonormal_iff_ite.mp (B v).orthonormal]; simp
  rw [ite_eq_right h]
  obtain ⟨v,hv⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ v) ((B v).orthonormal.2 hv)

private theorem vanish_on_tensors (φ : V →L[ℂ] ℂ)
    (h : ∀ j : ∀ v, I v, φ (T fun v => B v (j v)) = 0) (x : ∀ v, W v) : φ (T x) = 0 := by
  have step (s : Finset S) : ∀ a : ∀ v, W v,
      (∀ v ∉ s, ∃ j, B v j = a v) → φ (T a) = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      intro a ha
      choose j hj using fun v => ha v (Finset.notMem_empty _)
      rw [← show (fun v => B v (j v)) = a from funext hj]
      exact h j
    | @insert v s hv ih =>
      intro a ha
      let L := φ.comp (T.toContinuousLinearMap a v)
      have hL (i : I v) : L (B v i) = 0 := by
        change φ (T (Function.update a v (B v i))) = 0
        apply ih
        intro w hw
        by_cases h' : w = v
        · subst w
          exact ⟨i, by rw [Function.update_self]⟩
        rw [Function.update_of_ne h']
        exact ha w (by simp [h',hw])
      have he := vanish_on_span (B v) L hL (x := a v) (by rw [(B v).dense_span]; exact trivial)
      change φ (T (Function.update a v (a v))) = 0 at he
      rwa [Function.update_eq_self] at he
  exact step Finset.univ x fun v hv => (hv (Finset.mem_univ v)).elim

end Basis

section Coordinates

variable {A : Type} [Group A] [TopologicalSpace A] {M : HaarData A}
  {Q : Submodule ℂ (A → ℂ)} {S : Type} [Fintype S] {H : S → Type} [∀ v, Group (H v)]
  [∀ v, TopologicalSpace (H v)] {N : ∀ v, HaarData (H v)}
  {D : ∀ v, Submodule ℂ (H v → ℂ)}

private theorem calibrate {u : A → ℂ} {p : A → ∀ v, H v} {b : ℂ} (hb : M.Calibrated N u p b)
    {c : ℝ} (hc : 0 < c) (hm : letI := M.measurable
                              letI : ∀ v, MeasurableSpace (H v) := fun v => (N v).measurable
                              MeasurePreserving p (M.vol.restrict (Function.support u))
                                (ENNReal.ofReal c • Measure.pi (fun v => (N v).vol))) :
    b * (c : ℂ) = 1 := by
  let := M.measurable
  let : ∀ v, MeasurableSpace (H v) := fun v => (N v).measurable
  obtain ⟨E, hE, hpos, heq⟩ := hb
  rw [← map_measureReal_apply hm.measurable hE, hm.map_eq, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal hc.le, Complex.ofReal_mul, ← mul_assoc] at heq
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne') (heq.trans (one_mul _).symm)

private theorem product_basis (R : TestAction.{z} M Q) (P : ∀ v, TestAction.{t} (N v) (D v))
    (U : Set A) (u : A → ℂ) (p : A → ∀ v, H v) (i : (∀ v, H v) → A)
    (T : R.PureTensors P U i) (hu : ∀ x ∈ Function.support u, u x = 1)
    (hi : ∀ x ∈ Function.support u, (i (p x))⁻¹ * x ∈ U)
    (hσ : ∀ v, SigmaFinite (N v).vol) (hs : letI := M.measurable
                                           MeasurableSet (Function.support u))
    (c : ℝ) (hc : 0 < c) (hm : letI := M.measurable
                             letI : ∀ v, MeasurableSpace (H v) := fun v => (N v).measurable
                             MeasurePreserving p (M.vol.restrict (Function.support u))
                               (ENNReal.ofReal c • Measure.pi (fun v => (N v).vol))) :
    ∃ C : R.ProductBasis P U u p, C.c = c := by
  choose I B _ using fun v => exists_hilbertBasis ℂ (P v).V
  obtain ⟨J, e, he⟩ := extend_orthonormal _ (tensor_orthonormal B T.vec T.pairing)
  refine ⟨⟨c,hc,hσ,hs,hm,fun v => ↥(I v),B,J,e,?_,?_,?_⟩, rfl⟩
  · intro j
    rw [he]
    exact T.fixed _
  · intro x hx j
    let φ := innerSL ℂ (e (.inr j))
    refine vanish_on_span T.vec φ (vanish_on_tensors B T.vec φ ?_) (T.total x hx)
    intro k
    rw [← he k]
    exact e.orthonormal.2 (by simp)
  · intro x hx j k
    have hact (a) : R.π x (T.vec a) = R.π (i (p x)) (T.vec a) := by
      have heq := congrArg (R.π (i (p x))) (T.fixed a _ (hi x hx))
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left] at heq
      exact heq
    rw [hu x hx, one_mul, he j, he k, hact, T.action, T.pairing]

end Coordinates

open scoped CategoryTheory.MonObj

set_option maxHeartbeats 1000000 in
theorem heckePureTensors : HeckePureTensorsStatement.{z,t} := by
  intro h F _ _ G _ D τ S B hX M Q R H _ _ _ _ _ _ N L P e b u p i T hb
  let := M.measurable
  let := M.borel
  let : ∀ v, MeasurableSpace (H v) := fun v => (N v).measurable
  let : ∀ v, BorelSpace (H v) := fun v => (N v).borel
  let : ∀ v, (N v).vol.IsHaarMeasure := fun v => (N v).haar
  have hσ : ∀ v, SigmaFinite (N v).vol := fun _ => inferInstance
  let V : HaarData (∀ v, H v) := { vol := Measure.pi fun v => (N v).vol }
  obtain ⟨_,_,ho,hs,hu,hmap⟩ := h B hX
  obtain ⟨c,hc,hm⟩ := hmap e M V
  have hi (x) (hx : x ∈ Function.support u) : (i (p x))⁻¹ * x ∈ B.outsideUnits := by
    constructor
    · rw [mem_awayKernel_iff_projection, map_mul, map_inv]
      unfold i p
      rw [e.symm_apply_apply, finiteSetProjection_insertion, inv_mul_cancel]
    · intro v hv
      have hv' : Sum.inr v ∉ S := fun h => hv (Finset.mem_preimage.mpr h)
      unfold i
      rw [map_mul, map_inv, atPlace_finiteSetInsertion_of_not_mem F G S _ hv', inv_one, one_mul]
      exact (hs x).mp hx v hv
  obtain ⟨C,hC⟩ := product_basis R P B.outsideUnits u p i T hu hi hσ ho.measurableSet c hc hm
  exact ⟨C, by rw [hC]; exact calibrate hb hc hm⟩

end Langlands.Stabilization.Global
